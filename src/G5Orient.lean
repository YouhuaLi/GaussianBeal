import G5Cast
import G5Grid
noncomputable section
namespace GB33.Golden
open Grid335 Sieve335
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
variable {r s : G}

theorem reflected (h : Targets r s) : Targets (star r) (star s) := by
  obtain ⟨w,hw,c⟩ := h.second
  obtain ⟨y,hy⟩ := h.first
  let f : G →+* G := starRingEnd G
  have n (x : G) : N (star x)=N x := by simp [N]
  refine ⟨⟨star y,?_⟩,⟨star w,?_,?_⟩,by simpa using h.nr,by simpa [n] using h.smallR,
    by simpa [n] using h.smallS⟩
  · have u : f (P r s)=P (star r) (star s) := by simp [P,f,map_ofNat,starRingEnd_apply]
    rw [←u,hy,map_mul,map_neg,map_ofNat,map_pow];rfl
  · change H (f r) (f s)=f w ^10
    rw [←H_mod,hw,map_pow]
  · simpa [f,map_ofNat,starRingEnd_apply] using c.map f

theorem flipped (h : Targets r s) : Targets (-r) (-s) := by
  let i : G := ⟨0,1⟩
  obtain ⟨w,hw,⟨a,b,g⟩⟩ := h.second
  obtain ⟨y,hy⟩ := h.first
  refine ⟨⟨i*y,?_⟩,⟨i*w,?_,⟨a,-i*b,?_⟩⟩,by simpa using h.nr,
    by simpa using h.smallR,by simpa using h.smallS⟩
  · rw [show P (-r) (-s)= -P r s by unfold P;ring,hy,mul_pow,show i^2= -1 by decide];ring
  · rw [show H (-r) (-s)= -H r s by unfold H P Q R4;ring,hw,mul_pow,show i^10= -1 by decide];ring
  · rw [show -i*b*(i*w)= -(i^2)*(b*w) by ring,show i^2= -1 by decide,neg_neg,one_mul];exact g

theorem quadrant (h : Targets r s) : ∃ r s : G, Targets r s ∧ 0≤r.re ∧ 0≤r.im := by
  have aux {u v : G} (k : Targets u v) (a : 0≤u.re) :
      ∃ r s : G, Targets r s ∧ 0≤r.re ∧ 0≤r.im := by
    by_cases b : 0≤u.im
    · exact ⟨u,v,k,a,b⟩
    exact ⟨star u,star v,reflected k,a,show 0≤ -u.im by omega⟩
  by_cases a : 0≤r.re
  · exact aux h a
  exact aux (flipped h) (show 0≤ -r.re by omega)

def image5 (b : Bool) (a d u v : ℕ) : GoldenScan.Pair :=
  ((3*(a:ℤ)+sign b*(3*(d:ℤ)))%5,((u:ℤ)+sign b*(v:ℤ))%5)
set_option synthInstance.maxSize 3000 in
theorem pick_table : ∀ a b u v : Fin 5,
    image5 true a b u v∈GoldenScan.use5 → image5 false a b u v∈GoldenScan.use5 →
    (u.val,v.val)∈picks a b := by decide +kernel

theorem pick_of (t : Targets r s) {a b x y u v : ℕ} (hu : u<5) (hv : v<5)
    (ra : r.re=3*a) (rb : r.im=3*b) (su : s.re=5*x+u-645) (sv : s.im=5*y+v-645) :
    (u,v)∈picks a b := by
  have eq (k : Bool) : image5 k (a%5) (b%5) u v=tuple 5 (sign k) r s := by
    cases k <;> simp [image5,tuple,residue,ra,rb,su,sv,sign] <;> omega
  have h := pick_table ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨b%5,Nat.mod_lt _ (by decide)⟩ ⟨u,hu⟩ ⟨v,hv⟩
    (by rw [show image5 true (a%5) (b%5) u v= _ from eq true];exact fifth_gate t true)
    (by rw [show image5 false (a%5) (b%5) u v= _ from eq false];exact fifth_gate t false)
  simpa only [picks,Nat.mod_mod] using h
end GB33.Golden
