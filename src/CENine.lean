import CEDirections
namespace FourthEleven.Nine
set_option maxRecDepth 36000
set_option maxHeartbeats 12000000

private theorem centered (x : ℤ) :
    ∃ y u : ℤ, x=y+3*u ∧ (y=0 ∨ y=1 ∨ y= -1) := by
  refine ⟨x-3*((x+1)/3),(x+1)/3,?_,?_⟩ <;> omega

private theorem frob (z : G) : ∃ u : G, star (z^3)=z+3*u := by
  have f (x : ℤ) : ∃ y : ℤ, x^3-x=3*y := by
    obtain ⟨a,b,h,ha⟩ := centered x
    refine ⟨3*a^2*b+9*a*b^2+9*b^3-b,?_⟩
    rw [h]
    rcases ha with rfl|rfl|rfl <;> ring
  obtain ⟨u,hu⟩ := f z.re
  obtain ⟨v,hv⟩ := f z.im
  refine ⟨⟨u-z.re*z.im^2,v-z.im*z.re^2⟩,?_⟩
  apply Zsqrtd.ext <;> simp [pow_succ] <;> linarith only [hu,hv]

def tiny : List G := [0,1,-1,⟨0,1⟩,⟨0,-1⟩]

private theorem root (x : G) (b : ℕ) (h : N x=4*b^2) :
    ∃ y∈tiny, ∃ u : G, x=y+3*u := by
  have he : x.re^2+x.im^2=4*(b:ℤ)^2 := by
    have hh : (N x:ℤ)=4*(b:ℤ)^2 := by exact_mod_cast h
    rw [N,GaussianInt.abs_natCast_norm,Zsqrtd.norm_def] at hh
    linarith only [hh]
  obtain ⟨a,u,e1,ha⟩ := centered x.re
  obtain ⟨d,v,e2,hd⟩ := centered x.im
  obtain ⟨t,w,e3,ht⟩ := centered (b:ℤ)
  have he' : a^2+d^2-4*t^2=3*(8*t*w+12*w^2-2*a*u-3*u^2-2*d*v-3*v^2) := by
    rw [e1,e2,e3] at he
    linarith only [he]
  refine ⟨⟨a,d⟩,?_,⟨u,v⟩,?_⟩
  · have ne : a=0 ∨ d=0 := by
      by_contra! hn
      generalize 8*t*w+12*w^2-2*a*u-3*u^2-2*d*v-3*v^2=m at he'
      rcases ha.resolve_left hn.1 with rfl|rfl <;> rcases hd.resolve_left hn.2 with rfl|rfl <;>
        rcases ht with rfl|rfl|rfl <;> norm_num at he' <;> omega
    rcases ha with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> first | decide | omega
  · apply Zsqrtd.ext <;> simp [e1,e2]

theorem small {p q c : G} {f : Form} (h : Tight 5 c f p q) :
    ∃ y∈tiny, ∃ u : G, K f p q=y+3*u := by
  obtain ⟨b,hb⟩ := h.fourth
  apply root _ b
  suffices hh : N (K f p q)^2=(4*b^2)^2 by nlinarith
  have e := jacSquare f p q
  rw [h.dc,h.value,neg_sq,show 4*H f p q^3+4*c*(c^5)^2=4*(H f p q^3+(c^5)^2*c) by ring] at e
  rw [←normPow,e,normMul,hb,show N 4=16 by decide]
  ring

def testAt (c : G) (f : Form) (y : G) :=
  let x := star (-(y*f.e+K f 0 1*c^5))
  let z := star (y*f.a+K f 1 0*c^5)
  !(Lines.sm 9 (V f x z + (star c)^3*c^5))

def check (c : G) (f : Form) := tiny.all (testAt c f)

private theorem step {c v w : G} (e : ∃ u : G, v=c*w^3+3*u) :
    ∃ u : G, star v=star c*w+3*u := by
  obtain ⟨u,h⟩ := e
  obtain ⟨s,hs⟩ := frob w
  refine ⟨star c*s+star u,?_⟩
  rw [h,star_add,star_mul,hs,star_mul,show star (3:G)=3 by decide]
  ring

theorem sound {p q c : G} {f : Form} (h : Tight 5 c f p q) (e : check c f=true) : False := by
  obtain ⟨y,hy,u,hu⟩ := small h
  have a := jacCross f p q 0 1
  have b := jacCross f p q 1 0
  have h0 : V f 0 1=f.e := by simp [V]
  have h1 : V f 1 0=f.a := by simp [V]
  rw [h.dc,h0,h.value,hu,mul_one,mul_zero,sub_zero] at a
  rw [h.dc,h1,h.value,hu,mul_zero,mul_one,zero_sub] at b
  obtain ⟨r,hr⟩ := step (c:=c) (w:=p)
    (v:= -(y*f.e+K f 0 1*c^5))
    ⟨u*f.e-2*H f p q*H f 0 1*p-3*c*p^3,by linear_combination a⟩
  obtain ⟨s,hs⟩ := step (c:=c) (w:=q)
    (v:= y*f.a+K f 1 0*c^5)
    ⟨-u*f.a-2*H f p q*H f 1 0*q-3*c*q^3,by linear_combination -b⟩
  have ok := List.all_eq_true.mp e y hy
  unfold testAt at ok
  dsimp only at ok
  have mv : V f (star c*p) (star c*q) = -((star c)^3*c^5) := by
    rw [←mul_neg,←h.value]
    unfold V
    ring
  have use := Lines.cubic_step f (star c*p) (star c*q) r s
  rw [mv,sub_neg_eq_add] at use
  rw [hr,hs,(Lines.sm_ok 9 _).mpr use] at ok
  contradiction
#print axioms sound
end FourthEleven.Nine
