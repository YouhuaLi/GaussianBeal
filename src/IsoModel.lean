import IsoPoints
import TwinTransfer

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2400

open Twin (fifthFactor)

variable {a b u d m q : G} {j : Case}

theorem div_five (h : d∣5) :
    ∃ D w : G, (D=1 ∨ D=5 ∨ D=pi true ∨ D=pi false) ∧ IsUnit w ∧ d=w*D := by
  obtain ⟨v,e⟩ := h
  have h5 : pi true*pi false=d*v := (pair_five true).trans e
  rcases (pi_prime true).dvd_or_dvd (show pi true∣d*v from ⟨_,h5.symm⟩) with f|f
  · obtain ⟨r,rfl⟩ := f
    have g : pi false=r*v := mul_left_cancel₀ (pi_prime true).ne_zero (by rw [h5,mul_assoc])
    rcases (pi_prime false).irreducible.isUnit_or_isUnit g with n|n
    · exact ⟨pi true,r,.inr (.inr (.inl rfl)),n,mul_comm ..⟩
    obtain ⟨w,hw⟩ := n
    exact ⟨5,↑w⁻¹,.inr (.inl rfl),w⁻¹.isUnit,by
      rw [e,←hw,mul_comm (↑w⁻¹:G),mul_assoc,Units.mul_inv,mul_one]⟩
  obtain ⟨r,rfl⟩ := f
  have g : pi false=d*r := mul_left_cancel₀ (pi_prime true).ne_zero (by rw [h5];ring)
  rcases (pi_prime false).irreducible.isUnit_or_isUnit g with n|n
  · exact ⟨1,d,.inl rfl,n,(mul_one _).symm⟩
  obtain ⟨w,hw⟩ := n
  exact ⟨pi false,↑w⁻¹,.inr (.inr (.inr rfl)),w⁻¹.isUnit,by
    rw [g,←hw,mul_comm (↑w⁻¹:G),mul_assoc,Units.mul_inv,mul_one]⟩

def Factors5 (d a b : G) := ∃ w v : G, d*(a+b)=w^3 ∧ fifthFactor a b=d*v^3

theorem factor_fifth (p : IsCoprime a b) (h : a^5+b^5=q^3) :
    ∃ d : G, (d=1 ∨ d=5 ∨ d=pi true ∨ d=pi false) ∧ Factors5 d a b := by
  obtain ⟨e,v,de,_,ev,cp⟩ := Twin.fifth_transfer p
  have eq : e*(a+b)*v=q^3 := by
    rw [show e*(a+b)*v=(a+b)*(e*v) by ring,←ev,←h,fifthFactor]
    ring
  obtain ⟨w,h1⟩ := Cubic.gauss_factor cp eq
  obtain ⟨s,h2⟩ := Cubic.gauss_factor cp.symm ((mul_comm ..).trans eq)
  obtain ⟨D,r,m,n,rfl⟩ := div_five de
  have t := Cubic.gauss_unit r (Zsqrtd.norm_eq_one_iff.mpr n)
  refine ⟨D,m,r*w,r^3*s,?_,?_⟩
  · rw [mul_pow,←h1,show r^3*(r*D*(a+b))=r^4*(D*(a+b)) by ring,t,one_mul]
  rw [ev,h2,mul_pow,show (r^3)^3=r*(r^4)^2 by ring,t]
  ring

theorem Factors5.conj (h : Factors5 (pi false) a b) : Factors5 (pi true) (star a) (star b) := by
  obtain ⟨w,v,n,f⟩ := h
  refine ⟨star w,star v,?_,?_⟩
  · have j := congrArg star n
    rw [star_mul,star_add,star_pow,show star (pi false)=pi true by decide,mul_comm] at j
    exact j
  have j := congrArg star f
  simp only [fifthFactor,star_add,star_mul,star_sub,star_pow,star_ofNat,
    show star (pi false)=pi true by decide] at j
  unfold fifthFactor
  linear_combination j

def numY (j : Case) (a b : G) := 20*j.δ*(a^2+b^2)

theorem model (p : Factors5 j.den a b) :
    ∃ u : G, u^3=numY j a b^2*(a+b)^2-j.k*(a+b)^6 := by
  obtain ⟨w,v,n,f⟩ := p
  refine ⟨4*j.δ*w^2*v,?_⟩
  calc
    _ = 64*j.δ^3*(w^3)^2*v^3 := by ring
    _ = 64*j.δ^2*(j.den*j.δ)*(a+b)^2*(j.den*v^3) := by rw [←n];ring
    _ = _ := by rw [j.factor,←f,fifthFactor,numY,Case.k];ring

#print axioms model
end GB355.Isogeny
