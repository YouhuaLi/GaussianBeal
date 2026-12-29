import DiffFactor
namespace QuartSum
open GaussianBealOdd QuartDiff Twin
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
variable {a b c x y u v : G} {p : ℕ}

theorem fourth_mod (h : ¬ ram ∣ a) : (4:G) ∣ a^4-1 := by
  have hn : N a % 2 = 1 := by
    by_contra hh
    exact h (even_ram (by omega))
  have ne := N_cast a
  have h2 : (2:G) ∣ a^2-1 := by
    refine ⟨⟨(a.re^2-a.im^2-1)/2,a.re*a.im⟩,?_⟩
    apply Zsqrtd.ext
    · simp [sq] at ne ⊢
      omega
    · simp [sq];ring
  obtain ⟨d,hd⟩ := h2
  have hs : a^2=2*d+1 := by linear_combination hd
  exact ⟨d^2+d,by rw [show a^4=(a^2)^2 by ring,hs];ring⟩

theorem out_odd (s : Solution a b c 4 4 p) (hp : 5 ≤ p) : ¬ram ∣ c := by
  intro hd
  have ha := fourth_mod (a:=a) (fun hh => ram_prime.not_isUnit (s.ac.isUnit_of_dvd' hh hd))
  have hb := fourth_mod (a:=b) (fun hh => ram_prime.not_isUnit (s.bc.isUnit_of_dvd' hh hd))
  have hc : (4:G) ∣ c^p := (show (4:G) ∣ ram^4 from ⟨-1,by decide⟩).trans
    ((pow_dvd_pow_of_dvd hd 4).trans (pow_dvd_pow _ (by omega : 4 ≤ p)))
  have h : (4:G) ∣ 2 := by
    rw [show (2:G)=c^p-((a^4-1)+(b^4-1)) by linear_combination s.eqn]
    exact dvd_sub hc (dvd_add ha hb)
  obtain ⟨d,hd⟩ := h
  have z := congrArg N hd
  rw [N_mul,show N 2=4 by decide,show N 4=16 by decide] at z
  omega

def X (a b : G) := a^2+J*b^2
def Y (a b : G) := a^2-J*b^2

theorem coprime (s : Solution a b c 4 4 p) (hp : 5 ≤ p) (h : X a b*Y a b=c^p) :
    IsCoprime (X a b) (Y a b) := by
  have ho : ¬ram ∣ X a b := by
    intro hd
    exact out_odd s hp (ram_prime.dvd_of_dvd_pow (by rw [←h];exact dvd_mul_of_dvd_left hd _))
  have ct : IsCoprime (X a b) 2 :=
    ((ram_prime.coprime_iff_not_dvd.mpr ho).symm.pow_right).of_isCoprime_of_dvd_right two_ram
  apply isRelPrime_iff_isCoprime.mp
  intro d dx dy
  have cp := ct.of_isCoprime_of_dvd_left dx
  have da : d ∣ a^2 := cp.dvd_of_dvd_mul_left (by
    rw [show 2*a^2=X a b+Y a b by unfold X Y;ring]
    exact dvd_add dx dy)
  have db : d ∣ b^2 := cp.dvd_of_dvd_mul_left (by
    rw [show 2*b^2=(-J)*(X a b-Y a b) by
      unfold X Y
      rw [show a^2+J*b^2-(a^2-J*b^2) = 2*(J*b^2) by ring]
      rw [show -J*(2*(J*b^2))=(-J*J)*(2*b^2) by ring,show -J*J=1 by decide,one_mul]]
    exact dvd_mul_of_dvd_right (dvd_sub dx dy) _)
  exact (s.ab.pow_left.pow_right).isUnit_of_dvd' da db

structure Roots (a b x y : G) (p : ℕ) : Prop where
  cp : IsCoprime (x^p) (y^p)
  plus : x^p+y^p=2*a^2
  minus : x^p-y^p=2*J*b^2
  nx : N x%2=1
  ny : N y%2=1
  lx : N x^p<2^62
  ly : N y^p<2^62
  ne : x ≠ y
  neg : x ≠ -y

theorem roots (s : Solution a b c 4 4 p) (hp : Nat.Prime p) (hl : 5 ≤ p)
    (ha : N a^4<2^120) (hb : N b^4<2^120) :
    ∃ x y : G, Roots a b x y p := by
  have h : X a b*Y a b=c^p := by
    unfold X Y
    rw [show (a^2+J*b^2)*(a^2-J*b^2)=a^4-J^2*b^4 by ring,show J^2= -1 by decide]
    linear_combination s.eqn
  have cp := coprime s hl h
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨x,hx⟩ := extract odd cp h
  obtain ⟨y,hy⟩ := extract odd cp.symm ((mul_comm _ _).trans h)
  rw [hx,hy] at h cp
  have out := out_odd s hl
  have o (z w : G) (hz : z^p*w^p=c^p) : N z%2=1 := by
    by_contra hn
    apply out
    apply ram_prime.dvd_of_dvd_pow (n:=p)
    rw [←hz]
    exact dvd_mul_of_dvd_left (dvd_pow (even_ram (by omega : N z%2=0)) hp.ne_zero) _
  have la : N (a^2) < 2^60 := by
    rw [N_pow]
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul,←pow_mul]
    exact ha
  have lb : N (J*b^2) < 2^60 := by
    rw [N_mul,show N J=1 by decide,one_mul,N_pow]
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul,←pow_mul]
    exact hb
  have px : x^p+y^p=2*a^2 := by rw [←hx,←hy];unfold X Y;ring
  have py : x^p-y^p=2*J*b^2 := by rw [←hx,←hy];unfold X Y;ring
  refine ⟨x,y,cp,px,py,o x y h,o y x ((mul_comm _ _).trans h),?_,?_,?_,?_⟩
  · rw [←N_pow,←hx]
    unfold X
    have := estimate_sum (a^2) (J*b^2)
    omega
  · rw [←N_pow,←hy]
    unfold Y
    rw [sub_eq_add_neg]
    have he := estimate_sum (a^2) (-(J*b^2))
    rw [N_neg] at he
    omega
  · intro he
    rw [he,sub_self] at py
    exact (mul_ne_zero (by decide : (2:G)*J ≠ 0)
      (pow_ne_zero _ ((nontrivial_iff _).mp s.hb).1)) py.symm
  · intro he
    rw [he,odd.neg_pow,neg_add_cancel] at px
    exact (mul_ne_zero (by decide : (2:G) ≠ 0)
      (pow_ne_zero _ ((nontrivial_iff _).mp s.ha).1)) px.symm

theorem limit_exp (r : Roots a b x y p) (ha : 2 ≤ N a) : p < 40 := by
  by_contra! hn
  have unit (z : G) (o : N z%2=1) (h : N z^p<2^62) : N z=1 := by
    by_contra h1
    have hl : 3 ≤ N z := by omega
    have ht := (Nat.pow_le_pow_left hl 40).trans (Nat.pow_le_pow_right (by omega : 0 < N z) hn)
    exact (show ¬ (3:ℕ)^40 < 2^62 by decide) (ht.trans_lt h)
  have he := estimate_sum (x^p) (y^p)
  rw [r.plus,N_mul,N_pow,N_pow,N_pow,unit x r.nx r.lx,unit y r.ny r.ly,
      one_pow,show N 2=4 by decide] at he
  have := Nat.pow_le_pow_left ha 2
  omega

#print axioms roots
#print axioms limit_exp
end QuartSum
