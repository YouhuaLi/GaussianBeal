import IsoCancel
import IsoHeight
import IsoDescent

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

variable {a b k : G} {x y : K} {j : Case} {H : ℕ}

theorem phi_eq (na : a≠0) (nb : b≠0) (k m : G) (nm : m≠0) :
    phi (g k) (g a/g b)/g m=g (a^3+4*k*b^3)/g (m*a^2*b) := by
  unfold phi
  simp only [map_add,map_mul,map_pow,map_ofNat]
  field_simp [gn na,gn nb,gn nm]

theorem reduced (a b k m : G) (na : a≠0) (nb : b≠0) (nm : m≠0) :
    ∃ s u v : G, s≠0 ∧ v≠0 ∧ IsCoprime u v ∧
      a^3+4*k*b^3=s*u ∧ m*a^2*b=s*v ∧ phi (g k) (g a/g b)/g m=g u/g v := by
  have n : m*a^2*b≠0 := mul_ne_zero (mul_ne_zero nm (pow_ne_zero _ na)) nb
  obtain ⟨s,u,v,h,f,p⟩ := split_gcd (a:=a^3+4*k*b^3) n
  have ns := mul_ne_zero_iff.mp (show s*v≠0 by rwa [←f])
  exact ⟨s,u,v,ns.1,ns.2,p,h,f,by
    rw [phi_eq na nb k m nm,h,f,map_mul,map_mul,mul_div_mul_left _ _ (gn ns.1)]⟩

def tripCost (j : Case) := 16*N (243*(4*j.k)^3)

/-- The factor 4k is taken to the third power only, by joint cancellation. -/
theorem trip_height (p : On (g j.k) x y) (n : b≠0) (q : IsCoprime a b)
    (e : x=g a/g b) (bt : Bound j.c (trip (g j.k) x) H) :
    ht j.c a b ^ 9 ≤ tripCost j * H := by
  have na : a≠0 := fun z => first_ne p (by rw [e,z,map_zero,zero_div])
  obtain ⟨r,u,v,nr,nv,cp,eu,ev,f⟩ := reduced a b j.k 1 na n (by decide)
  rw [map_one,div_one,←e] at f
  rw [one_mul] at ev
  have nu : u≠0 := fun z => phi_ne p (by rw [f,z,map_zero,zero_div])
  obtain ⟨d,l,m,nd,nm,cl,el,em,h⟩ := reduced u v j.dual 9 nu nv (by decide)
  rw [←f,j.dual_eq,map_ofNat] at h
  have w := bt.min nm cl h
  have a1 : d∣u^3+(-27*(4*j.k))*v^3 := by
    rw [show -27*(4*j.k)=4*j.dual by unfold Case.dual;ring,el]
    exact dvd_mul_right ..
  have g1 := leN (show 243*(4*j.k)^3≠0 by cases j <;> decide)
    (joint_dvd q nr nd eu ev cp a1 (show d∣9*u^2*v from ⟨m,em⟩))
  have t1 := ht_map (k:=j.k) (m:=1) (c:=j.c) (d:=9*j.c) a b
    (by cases j <;> decide) (by cases j <;> decide) (by cases j <;> decide)
  have t2 := ht_map (k:=j.dual) (m:=9) (c:=9*j.c) (d:=j.c) u v
    (by cases j <;> decide) (by cases j <;> decide) (by cases j <;> decide)
  rw [one_mul,eu,ev,ht_mul] at t1
  rw [el,em,ht_mul] at t2
  calc
    _ = (ht j.c a b ^3)^3 := by ring
    _ ≤ (2*(N r*ht (9*j.c) u v))^3 := Nat.pow_le_pow_left t1 _
    _ = 8*N r^3*ht (9*j.c) u v^3 := by ring
    _ ≤ 8*N r^3*(2*(N d*ht j.c l m)) := Nat.mul_le_mul_left _ t2
    _ = 16*N (r^3*d)*ht j.c l m := by rw [N_mul,N_pow]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ g1) w

end GB355.Isogeny
