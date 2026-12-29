import G5Orient
noncomputable section
namespace GB33.Golden
open Grid335 Sieve335
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
variable {r s : G}

theorem rectangle (t0 : Targets r s) :
    ∃ r s : G, ∃ a b x y u v : Nat, Targets r s ∧ a<264 ∧ b<264 ∧ x<258 ∧ y<258 ∧
    a+b≠0 ∧ 9*(a^2+b^2)≤624000 ∧ r.re=3*a ∧ r.im=3*b ∧ s.re=5*x+u-645 ∧ s.im=5*y+v-645 ∧
    (u,v)∈picks a b := by
  obtain ⟨r,s,t,rx,ry⟩ := quadrant t0
  have m := coord_bound r 790 (by have := t.smallR;omega) (by decide)
  have n : (-644≤s.re ∧ s.re≤644) ∧ (-644≤s.im ∧ s.im≤644) := by
    have b : (N s:ℤ)≤416000 := by exact_mod_cast t.smallS
    rw [N_cast] at b
    have cap (u v : ℤ) (h : u^2+v^2≤416000) : -644≤u ∧ u≤644 := by
      by_contra! e
      have p : u≤ -645 ∨ 645≤u := by omega
      rcases p with p|p <;> nlinarith [sq_nonneg v]
    exact ⟨cap _ _ b,cap s.im s.re (by linarith only [b])⟩
  have d := divisible t
  let a := r.re.toNat/3
  let b := r.im.toNat/3
  let x := (s.re+645).toNat/5
  let y := (s.im+645).toNat/5
  let u := (s.re+645).toNat%5
  let v := (s.im+645).toNat%5
  have ra : r.re=3*a := by unfold a;omega
  have rb : r.im=3*b := by unfold b;omega
  have su : s.re=5*x+u-645 := by unfold x u;omega
  have sv : s.im=5*y+v-645 := by unfold y v;omega
  have hx : x<258 := by unfold x;omega
  have hy : y<258 := by unfold y;omega
  have non : a+b≠0 := by
    intro e
    apply t.nr
    ext1 <;> simp <;> omega
  have small : 9*(a^2+b^2)≤624000 := by
    have e : (N r:ℤ)≤624000 := by exact_mod_cast t.smallR
    rw [N_cast,ra,rb] at e
    have u' : (9:ℤ)*((a:ℤ)^2+(b:ℤ)^2)≤624000 := by linarith only [e]
    exact_mod_cast u'
  exact ⟨r,s,a,b,x,y,u,v,t,by unfold a;omega,by unfold b;omega,hx,hy,non,small,ra,rb,su,sv,
    pick_of t (a:=a) (b:=b) (x:=x) (y:=y) (u:=u) (v:=v)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ra rb su sv⟩

theorem screen_absurd {a b c d e f g h z i : Nat}
    (ha : a.testBit i=true) (hb : b.testBit i=true) (hc : c.testBit i=true)
    (hd : d.testBit i=true) (he : e.testBit i=true) (hf : f.testBit i=true)
    (hg : g.testBit i=true) (hh : h.testBit i=true) (hz : z.testBit i=true)
    (ok : ((a &&& b &&& c &&& d &&& e == 0) ||
      ((a &&& b &&& c &&& d &&& e &&& f &&& g == 0) ||
      (a &&& b &&& c &&& d &&& e &&& f &&& g &&& h &&& z == 0)))=true) : False := by
  simp only [Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with q|q|q <;>
    have k := congrArg (fun n : Nat => n.testBit i) q <;>
    simp [ha,hb,hc,hd,he,hf,hg,hh,hz] at k
end GB33.Golden
