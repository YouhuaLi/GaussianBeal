import IsoField
import IsoChoice

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

abbrev L (d : K) := QuadraticAlgebra K d 0
abbrev emb (d : K) : K →+* L d := algebraMap K (L d)

def beta (d A y : K) : L d := ⟨y,A⟩
def IsCube {R : Type*} [CommRing R] (p : R) : Prop := ∃ z : R, p=z^3

variable {d A x y z t : K}

theorem IsCube.mul {R : Type*} [CommRing R] {p q : R} (a : IsCube p) (b : IsCube q) :
    IsCube (p*q) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u*v,(mul_pow ..).symm⟩

theorem unscale {a : K} {p : L d} (na : a≠0) (q : IsCube (emb d a^3*p)) : IsCube p := by
  obtain ⟨r,hr⟩ := q
  refine ⟨emb d a⁻¹*r,?_⟩
  rw [mul_pow,←hr,←mul_assoc,←mul_pow,←map_mul,inv_mul_cancel₀ na,map_one,one_pow,one_mul]

theorem beta_conj (e : On (A^2*d) x y) :
    beta d (-A) y*beta d A y=emb d x^3 := by
  rw [←map_pow]
  unfold On at e
  ext1 <;> simp [beta,emb,-map_pow]
  <;> first | ring1 | linear_combination e

theorem IsCube.conj {p : L d} (a : IsCube p) : IsCube (star p) := by
  obtain ⟨r,rfl⟩ := a
  exact ⟨star r,star_pow _ _⟩

theorem beta_star (d A y : K) : star (beta d A y)=beta d (-A) y := by
  ext1 <;> simp [beta]

theorem beta_cancel (p : On (A^2*d) x y) (q : On (A^2*d) t z) (nx : x≠0) (nt : t≠0)
    {v : L d} (a : IsCube (beta d A y*beta d A z))
    (b : IsCube (beta d A y*beta d A z*v)) : IsCube v := by
  have h := a.conj.mul b
  rw [star_mul,beta_star,beta_star] at h
  have u : beta d (-A) z*beta d (-A) y*(beta d A y*beta d A z*v)=emb d (x*t)^3*v := by
    rw [map_mul,mul_pow,←beta_conj p,←beta_conj q]
    ring
  rw [u] at h
  exact unscale (mul_ne_zero nx nt) h

def rep {m : G} (w : J m) : L (g (disc m)) := ⟨g w.re+g w.im/2,g w.im/2⟩

variable {m v b e : G}
theorem rep_mul (u r : J m) : rep (u*r)=rep u*rep r := by
  ext1 <;> simp [rep]
  all_goals try simp [disc,map_ofNat]
  all_goals ring

theorem rep_cube (u : J m) : rep (u^3)=(rep u)^3 := by
  simp only [pow_succ,pow_zero,one_mul,rep_mul]

theorem rep_mark (n : b≠0) (h : y=g e/g b^3) :
    rep (mark m v b e)=emb (g (disc m)) (g b)^3*beta (g (disc m)) (4*g v) y := by
  have f := (eq_div_iff (pow_ne_zero _ (gn n))).mp h
  rw [←map_pow]
  ext1 <;> simp [rep,mark,emb,beta,-map_pow,map_ofNat] <;> simp [←f] <;> ring

def Options (d A y : K) (t : G) (ok : Prop) : Prop :=
  IsCube (beta d A y) ∨
    (ok ∧ ∃ f : G, (f=t ∨ f= -t) ∧ IsCube (beta d A y*beta d A (g f)))

theorem Choice.options {s : G} {ok : Prop} (c : Choice m v b e s ok)
    (n : b≠0) (h : y=g e/g b^3) : Options (g (disc m)) (4*g v) y s ok := by
  rcases c with ⟨r,q⟩|⟨ho,f,hf,r,q⟩
  · left
    apply unscale (gn n)
    exact ⟨rep r,by rw [←rep_mark n h,q,rep_cube]⟩
  right
  refine ⟨ho,f,hf,unscale (gn n) ⟨rep r,?_⟩⟩
  have he := congrArg rep q
  rw [rep_mul,rep_cube,rep_mark n h,rep_mark (b:=1) (y:=g f) (by decide) (by simp)] at he
  simpa only [map_one,one_pow,one_mul,mul_assoc] using he

end GB355.Isogeny
