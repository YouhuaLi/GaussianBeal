import IsoApprox
import Mathlib.RingTheory.PrincipalIdealDomain

namespace GB355.Isogeny
open Ideal
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def pi (s : Bool) : G := if s then ⟨2,1⟩ else ⟨2,-1⟩
theorem pair_five (s : Bool) : pi s*pi (!s)=5 := by cases s <;> decide
theorem of_prime_norm {s : G} (hp : (N s).Prime) : Prime s := by
  apply Irreducible.prime
  refine ⟨((nontrivial_iff _).mp hp.two_le).2,?_⟩
  intro a b h
  have hh : N a * N b = N s := by rw [← N_mul,← h]
  have hd : N a ∣ N s := ⟨N b,hh.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with e|e
  · exact .inl (Zsqrtd.norm_eq_one_iff.mp e)
  rw [e] at hh
  exact .inr (Zsqrtd.norm_eq_one_iff.mp
    ((Nat.mul_left_cancel hp.pos (hh.trans (Nat.mul_one _).symm))))

theorem pi_prime (s : Bool) : Prime (pi s) := of_prime_norm (by cases s <;> decide)
theorem ram_prime : Prime ram := of_prime_norm (by decide)

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
lemma line_le {x y : R} (e : y∣x) : line x ≤ line y :=
  (line y).span_singleton_le_iff_mem.mpr (Ideal.mem_span_singleton.mpr e)

omit [IsDomain R] in
theorem two_gen {x y d a b : R} (ha : d∣x^2) (hb : d∣x*y) (hc : d∣y^2)
    (h : a*x^2+b*y^2=d) : (line x + line y)^2=line d := by
  apply le_antisymm
  · rw [sq,add_mul,mul_add,mul_add,show line y*line x=line x*line y by rw [mul_comm]]
    simp only [line,Ideal.span_singleton_mul_span_singleton]
    rw [←sq,←sq]
    exact sup_le (sup_le (line_le ha) (line_le hb)) (sup_le (line_le hb) (line_le hc))
  let I := line x+line y
  have hx : x∈I := (le_sup_left : line x≤line x ⊔ line y) (Ideal.mem_span_singleton_self _)
  have hy : y∈I := (le_sup_right : line y≤line x ⊔ line y) (Ideal.mem_span_singleton_self _)
  apply (I^2).span_singleton_le_iff_mem.mpr
  rw [←h,sq,sq,sq]
  exact (I*I).add_mem ((I*I).mul_mem_left _ (Ideal.mul_mem_mul hx hx))
    ((I*I).mul_mem_left _ (Ideal.mul_mem_mul hy hy))

def ClassTwo (R : Type*) [CommRing R] := ∀ I : Ideal R, I≠⊥ → Twice I

namespace T

theorem lift_prime {p : G} {r : T} (pr : Prime p)
    (h : Twice (line (inc p)+line r)) (a : G)
    (f : w-inc a ∈ line (inc p)+line r) : Above (line (inc p)+line r) := by
  intro I le
  by_cases e : I≤line (inc p)+line r
  · rw [le_antisymm e le];exact h
  obtain ⟨x,hx,ne⟩ := SetLike.not_le_iff_exists.mp e
  let b := x.re+a*x.im
  have m : x-inc b∈line (inc p)+line r := by
    rw [show x-inc b=inc x.im*(w-inc a) by
      ext1 <;> simp [inc,w,b]; ring]
    exact Ideal.mul_mem_left _ _ f
  have t : ¬p∣b := by
    rintro ⟨d,g⟩
    apply ne
    have hb : inc b∈line (inc p)+line r := by
      rw [g,map_mul]
      exact (le_sup_left : line (inc p)≤line (inc p)⊔line r)
        (Ideal.mem_span_singleton.mpr (dvd_mul_right ..))
    exact (sub_add_cancel x (inc b)) ▸ Ideal.add_mem _ m hb
  obtain ⟨j,k,u⟩ := pr.coprime_iff_not_dvd.mpr t
  have hp : inc p∈I := le (show inc p∈line (inc p)+line r from
    (le_sup_left : line (inc p) ≤ line (inc p)⊔line r) (Ideal.mem_span_singleton_self _))
  have hb : inc b∈I := by simpa using I.sub_mem hx (le m)
  have one := I.add_mem (I.mul_mem_left (inc j) hp) (I.mul_mem_left (inc k) hb)
  rw [←map_mul,←map_mul,←map_add,u,map_one] at one
  rw [I.eq_top_iff_one.mpr one]
  exact Twice.top

def gamma (s : Bool) : T := if s then w+2*inc ii else (1-w)+2*inc ii

theorem over_ram (s : Bool) : Above (line (gamma s)) := by
  let r := gamma s
  let I := line (inc ram)+line r
  have rel : I^2=line r := by
    refine two_gen (a:=1-2*r) (b:=1) ⟨gamma (!s),?_⟩ (dvd_mul_left ..)
      (dvd_pow_self _ (by decide)) ?_ <;> cases s <;> decide
  have f : w-inc (if s then 0 else 1) ∈ I := by
    have p : inc ram ∈ I :=
      (le_sup_left : line (inc ram)≤line (inc ram) ⊔ line r) (Ideal.mem_span_singleton_self _)
    have q : r ∈ I :=
      (le_sup_right : line r≤line (inc ram) ⊔ line r) (Ideal.mem_span_singleton_self _)
    cases s
    · rw [show w-inc (if false then 0 else 1)=inc ram*inc ram-r by decide]
      exact I.sub_mem (I.mul_mem_left _ p) q
    rw [show w-inc (if true then 0 else 1)=r-inc ram*inc ram by decide]
    exact I.sub_mem q (I.mul_mem_left _ p)
  have u := lift_prime ram_prime (r:=r) ⟨_,by cases s <;> decide,rel⟩ _ f
  change Above (line r)
  rw [←rel];exact u.pow2

theorem over_five (s : Bool) : Above (line (inc (pi s))) := by
  let p := pi s
  let I := line (inc p)+line rad
  have cp : IsCoprime (inc p) (inc (-3*pi (!s))) := by
    apply IsCoprime.map _ inc
    apply (pi_prime s).coprime_iff_not_dvd.mpr
    intro e
    rcases (pi_prime s).dvd_or_dvd e with a|a
    · obtain ⟨d,h⟩ := a
      have b : N p∣N (-3) := ⟨N d,by rw [h,N_mul]⟩
      exact absurd b (by cases s <;> decide)
    have k : IsCoprime (pi s) (pi (!s)) := by
      cases s
      · exact ⟨⟨1,1⟩,⟨-1,0⟩,by decide⟩
      exact ⟨⟨-1,0⟩,⟨1,1⟩,by decide⟩
    exact (pi_prime s).not_isUnit (k.isUnit_of_dvd' dvd_rfl a)
  have e : rad^2=inc p*inc (-3*pi (!s)) := by cases s <;> decide
  have rel : I^2=line (inc p) := by
    obtain ⟨a,b,h⟩ := cp
    refine two_gen (a:=a) (b:=b) (dvd_pow_self _ (by decide))
      (dvd_mul_right ..) ⟨_,e⟩ ?_
    rw [e]
    linear_combination inc p*h
  have pa : inc p∈I :=
    (le_sup_left : line (inc p)≤line (inc p)⊔line rad) (Ideal.mem_span_singleton_self _)
  have pb : rad∈I :=
    (le_sup_right : line rad≤line (inc p)⊔line rad) (Ideal.mem_span_singleton_self _)
  have f : w-inc 3 ∈ I := by
    rw [show w-inc 3=3*rad-(inc (pi (!s))*w)*inc p by cases s <;> decide]
    exact I.sub_mem (I.mul_mem_left _ pb) (I.mul_mem_left _ pa)
  have u := lift_prime (pi_prime s) (r:=rad) ⟨_,by cases s <;> decide,rel⟩ _ f
  change Above (line (inc p))
  rw [←rel];exact u.pow2

theorem ten : Above (line (inc 10)) := by
  have h := ((over_ram true).mul (over_ram false)).mul ((over_five true).mul (over_five false))
  simp only [line,Ideal.span_singleton_mul_span_singleton] at h
  intro I l
  apply h I
  exact le_trans (line_le ⟨inc ii,by decide⟩) l

theorem class_two : ClassTwo T := by
  intro I n
  obtain ⟨y,h,a,b⟩ := control I n
  exact above_control (by decide) h ten a b

end T
end GB355.Isogeny
