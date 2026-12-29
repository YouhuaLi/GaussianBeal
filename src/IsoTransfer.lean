import IsoStrip
import I27CubicFactor

namespace GB355.Isogeny
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
variable {m : G} {x z w : J m} {s t r a u v : G}

theorem g_two : ClassTwo G := by
  intro I hI
  obtain ⟨x,hx⟩ := (IsPrincipalIdealRing.principal I).principal
  change I=Ideal.span {x} at hx
  rw [hx] at hI ⊢
  have n := mt Ideal.span_singleton_eq_bot.mpr hI
  exact ⟨x^2,pow_ne_zero _ n,line_pow x 2⟩

theorem split_gcd {a b : G} (h : b≠0) :
    ∃ s x y : G, a=s*x ∧ b=s*y ∧ IsCoprime x y := by
  let d := EuclideanDomain.gcd a b
  obtain ⟨x,hx⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨y,hy⟩ := EuclideanDomain.gcd_dvd_right a b
  have nd : d≠0 := left_ne_zero_of_mul (show d*y≠0 by rwa [←hy])
  refine ⟨d,x,y,hx,hy,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,mul_left_cancel₀ nd ?_⟩
  have hr := EuclideanDomain.gcd_eq_gcd_ab a b
  calc
    _ = (d*x)*EuclideanDomain.gcdA a b+(d*y)*EuclideanDomain.gcdB a b := by ring
    _ = _ := by rw [←hx,←hy,←hr,mul_one]

theorem cancel_cube {c d f : G} (n : c≠0) (e : c^3*d=f^3) : ∃ k : G, d=k^3 := by
  obtain ⟨k,rfl⟩ := g_two.cube_dvd n (show c^3∣f^3 from ⟨_,e.symm⟩)
  rw [mul_pow] at e
  exact ⟨_,mul_left_cancel₀ (pow_ne_zero _ n) e⟩

theorem transfer (p : IsCoprime x.re x.im) (h : x.norm=t*r) (ex : s^2*x.norm=a^3)
    (ei : s*x.im=u^3*v) (nu : u≠0) (nr : r≠0) (ht : t∣disc m) (hv : v∣disc m^2)
    (c : IsCoprime r (disc m)) : (∃ b : G, r=b^3) ∧ ∃ d : G, s^2*t=d^3 := by
  have e : (u^2)^3*(r*(v^2*t*x.im))=(a*x.im)^3 := by
    rw [mul_pow,←ex,h,show (u^2)^3*(r*(v^2*t*x.im))=(u^3*v)^2*(t*r)*x.im by ring,←ei]
    ring
  obtain ⟨k,hk⟩ := cancel_cube (pow_ne_zero 2 nu) e
  have cp : IsCoprime r (v^2*t*x.im) := by
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ (c.of_isCoprime_of_dvd_right ht)) ?_
    · exact (c.pow_right.of_isCoprime_of_dvd_right hv).pow_right
    exact (primitive_norm p).of_isCoprime_of_dvd_left (by rw [h];exact dvd_mul_left ..)
  obtain ⟨b,hb⟩ := Cubic.gauss_factor cp hk
  refine ⟨⟨b,hb⟩,cancel_cube (f:=a) (show b≠0 from fun g => nr (by rw [hb,g,zero_pow (by decide)])) ?_⟩
  rw [←hb,←ex,h]
  ring

theorem lift_cube [IsDomain (J m)] (C : ClassTwo (J m)) (sf : Squarefree (disc m))
    (hn : z.norm≠0) (hi : z.im≠0) (hz : z.norm=a^3)
    (ei : z.im=u^3*v) (hv : v∣disc m^2) : CubeUp z := by
  obtain ⟨s,b,d,hb,hd,p⟩ := split_gcd (a:=z.re) hi
  let x : J m := ⟨b,d⟩
  have hx : z=put m s*x := by ext1 <;> simp [put,x,hb,hd]
  have ex : s^2*x.norm=a^3 := by rw [←hz,hx,map_mul,put,QuadraticAlgebra.norm_algebraMap]
  have nn : x.norm ≠ 0 := right_ne_zero_of_mul (by rw [ex,←hz];exact hn : s^2*x.norm≠0)
  obtain ⟨t,r,td,h,c,w,hw⟩ := strip (x:=x) sf p
  obtain ⟨nt,nr⟩ := mul_ne_zero_iff.mp (show t*r≠0 by rwa [←h])
  have nu : u≠0 := by intro e;apply hi;rw [ei,e,zero_pow (by decide),zero_mul]
  obtain ⟨⟨b',hr⟩,⟨s',hs⟩⟩ := transfer p h ex (hd.symm.trans ei) nu nr td hv c
  have nw := norm_stripped nt h hw
  have wn : w≠0 := by intro g;apply pow_ne_zero 2 nr;rw [←nw,g,QuadraticAlgebra.norm_zero]
  have cp := cp_stripped (x:=x) p c hw nw
  have eq : w*star w=(put m b'^2)^3 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nw,hr,put,map_pow,map_pow]
    ring
  obtain ⟨q,unit,uunit,he⟩ := C.extract wn cp eq
  have nz : z≠0 := by intro g;apply hn;rw [g,QuadraticAlgebra.norm_zero]
  apply C.square_cube nz
  refine ⟨put m s'*q,unit,uunit,?_⟩
  rw [hx,mul_pow,hw,←mul_assoc,←map_pow,←map_mul,hs,map_pow,he]
  ring

end GB355.Isogeny
