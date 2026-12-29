import IsoBeta

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

/-- The three abscissae of a line section satisfy this equation. -/
def B (k x z r : K) := (x*z+x*r+z*r)^2-4*(x+z+r)*(x*z*r+k)
variable {k d A x y z t r f u l q : K}

theorem B.swap (k x z r : K) : B k z x r=B k x z r := by unfold B; ring
theorem B.rotate (k x z r : K) : B k x r z=B k x z r := by unfold B; ring

structure Line (k l q x r u : K) : Prop where
  sum : x+r+u=l^2
  pair : x*r+x*u+r*u= -2*l*q
  prod : x*r*u=q^2-k

theorem Line.third (h : Line k l q x r u) : On k u (l*u+q) := by
  unfold On
  linear_combination -u^2*h.sum+u*h.pair-h.prod

theorem Line.rel (h : Line k l q x r u) : B k x u r=0 := by
  rw [B.rotate,B,h.sum,h.pair,h.prod]
  ring

theorem Line.cube (h : Line (A^2*d) l q x r u) :
    beta d A (l*x+q)*beta d A (l*r+q)*beta d A (l*u+q)=(beta d A q)^3 := by
  rw [pow_succ,sq]
  ext1 <;> simp [beta]
  · linear_combination l*(q^2+d*A^2)*h.sum + l^2*q*h.pair + l^3*h.prod
  linear_combination 2*l*q*A*h.sum + l^2*A*h.pair

theorem line_of_two (p : On k x (l*x+q)) (e : On k r (l*r+q)) (n : x≠r) :
    Line k l q x r (l^2-x-r) := by
  unfold On at p e
  have j : x*r+x*(l^2-x-r)+r*(l^2-x-r)= -2*l*q := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr n)
    linear_combination p-e
  refine ⟨by ring,j,?_⟩
  linear_combination x*j-p

theorem chord (p : On (A^2*d) x y) (e : On (A^2*d) r f) (nx : x≠0) (nr : r≠0)
    (n : x≠r) (h : IsCube (beta d A y*beta d A f)) :
    ∃ u v : K, On (A^2*d) u v ∧ B (A^2*d) x u r=0 ∧ IsCube (beta d A v) := by
  let l := (y-f)/(x-r)
  let q := y-l*x
  have hy : y=l*x+q := by dsimp [q]; ring
  have hf : f=l*r+q := by
    have j : l*(x-r)=y-f := div_mul_cancel₀ _ (sub_ne_zero.mpr n)
    dsimp [q]
    linear_combination j
  have m := line_of_two (l:=l) (q:=q) (by rw [←hy];exact p) (by rw [←hf];exact e) n
  exact ⟨_,_,m.third,m.rel,beta_cancel p e nx nr h ⟨beta d A q,by rw [hy,hf]; exact m.cube⟩⟩

def Shift (k x z r : K) (ok : Prop) := x=z ∨ (ok ∧ B k x z r=0)

theorem Options.shift {s : G} {ok : Prop} (p : On k x y) (q : ok → On k r (g s))
    (nx : x≠0) (nr : r≠0) (h : Options d A y s ok) (e : k=A^2*d) :
    (ok ∧ x=r) ∨ ∃ u v : K, On k u v ∧ Shift k x u r ok ∧ IsCube (beta d A v) := by
  subst k
  rcases h with h|⟨ok,f,hf,h⟩
  · exact .inr ⟨x,y,p,.inl rfl,h⟩
  by_cases n : x=r
  · exact .inl ⟨ok,n⟩
  have b : On (A^2*d) r (g f) := by
    rcases hf with rfl|rfl
    · exact q ok
    unfold On
    rw [map_neg,neg_sq]
    exact q ok
  obtain ⟨u,v,hv,hb,hc⟩ := chord p b nx nr n h
  exact .inr ⟨u,v,hv,.inr ⟨ok,hb⟩,hc⟩

end GB355.Isogeny
