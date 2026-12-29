import IsoSeeds
import IsoResultant

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

def Base (j : Case) (x : K) : Prop := ∃ r ∈ seeds j, x=r.x
def Move (j : Case) (x z : K) : Prop := x=z ∨ ∃ r ∈ seeds j, B (g j.k) x z r.x=0

variable {j : Case} {x y u z : K}

theorem plain_base (h : Shift (g Case.plain.k) x (psi (g Case.plain.k) 15)
    (g Case.plain.rx) True) : Base .plain x := by
  rw [k_plain,x_plain,show psi 2000 15= -105 by norm_num [psi,phi]] at h
  rcases h with h|⟨_,h⟩
  · exact ⟨_,secondary_mem,h.trans secondary_x.symm⟩
  obtain ⟨a,b⟩ := seed_pair
  have m : (x-plusSeed.x)*(x-minusSeed.x)=0 := by
    rw [show (x-plusSeed.x)*(x-minusSeed.x)=
      x^2-(plusSeed.x+minusSeed.x)*x+plusSeed.x*minusSeed.x by ring,a,b]
    unfold B at h
    linear_combination h/125^2
  rcases mul_eq_zero.mp m with f|f
  · exact ⟨plusSeed,by decide,sub_eq_zero.mp f⟩
  exact ⟨minusSeed,by decide,sub_eq_zero.mp f⟩

theorem Move.of_shift (h : Shift (g j.k) x z (g j.rx) True) : Move j x z := by
  rcases h with e|⟨_,e⟩
  · exact .inl e
  exact .inr ⟨_,primary_mem j,by rw [small_x];exact e⟩

theorem joint (p : Shift (g Case.plain.k) x (psi (g Case.plain.k) u)
    (g Case.plain.rx) True) (q : B (g Case.plain.dual) u z 15=0)
    (n : u≠0) (m : z≠0) : Move .plain x (psi (g Case.plain.k) z) := by
  rw [Case.dual_eq,k_plain] at q
  rw [k_plain,x_plain] at p
  have h := psi_shift n m q
  right
  rw [k_plain]
  rcases p with rfl|⟨_,p⟩
  · exact ⟨_,secondary_mem,by rw [secondary_x];exact h⟩
  rcases combine p h seed_pair.1 seed_pair.2 with v|v
  · exact ⟨plusSeed,by decide,v⟩
  exact ⟨minusSeed,by decide,v⟩

/-- Complete descent step, keeping the abscissae only. -/
theorem descend (p : On (g j.k) x y) :
    Base j x ∨ ∃ t s : K, On (g j.k) t s ∧ Move j x (trip (g j.k) t) := by
  rcases first p with h|⟨u,v,h,a⟩
  · exact .inl ⟨_,primary_mem j,h.trans (small_x j).symm⟩
  rcases other h with ⟨rfl,rfl⟩|⟨t,s,b,c⟩
  · exact .inl (plain_base a)
  right
  refine ⟨t,s,b,?_⟩
  rcases c with rfl|⟨rfl,c⟩
  · exact Move.of_shift a
  exact joint a c (second_ne h) (phi_ne b)

end GB355.Isogeny
