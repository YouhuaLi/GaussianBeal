import SumGate

namespace QuartSum
open GaussianBealOdd Twin
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000
variable {a b x y : G} {k p n seed i j t u : ℕ} {gs : List Mask}

def num (k i j : ℕ) := width k*j+i

def diag (k i j : ℕ) :=
  (1 <<< num k i j) ||| (1 <<< num k (2*k-i) (2*k-j))

def scan (k i j : ℕ) (x : G) (s : ℕ) : List Mask → Bool
  | [] => (s &&& diag k i j) == s
  | g::gs =>
    let w := s &&& expanded g (tag g x)
    w == 0 || scan k i j x w gs

def cell (k n seed : ℕ) (gs : List Mask) (j i : ℕ) : Bool :=
  let x := pt k i j
  !((N x%2 == 1) && decide (N x ≤ n)) ||
    (seed.testBit (num k i j) && scan k i j x seed gs)

def block (k n seed : ℕ) (gs : List Mask) (start len : ℕ) :=
  spanB (fun j => spanB (cell k n seed gs j) 0 (width k)) start len

def Complete (k n seed : ℕ) (gs : List Mask) :=
  ∀ j, j < width k → spanB (cell k n seed gs j) 0 (width k) = true

theorem injective (hi : i < width k) (ht : t < width k)
    (h : num k i j = num k t u) : pt k i j = pt k t u := by
  unfold num at h
  have hm := congrArg (fun n => n % width k) h
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ht] at hm
  subst t
  have hj := Nat.eq_of_mul_eq_mul_left (by unfold width;omega : 0 < width k) (Nat.add_right_cancel h)
  rw [hj]

theorem opposite (hi : i < width k) (hj : j < width k) :
    pt k (2*k-i) (2*k-j) = -pt k i j := by
  unfold width at hi hj
  apply Zsqrtd.ext <;> simp [pt] <;> omega

theorem readScan {m : ℕ} (r : Roots a b x y p) (hi : i < width k) (hj : j < width k)
    (ht : t < width k) (hu : u < width k) (hx : x=pt k i j) (hy : y=pt k t u)
    (hit : m.testBit (num k t u) = true) (ok : gs.all (valid k p) = true)
    (h : scan k i j x m gs = true) : False := by
  induction gs generalizing m with
  | nil =>
    rw [scan,beq_iff_eq] at h
    have hh := congrArg (fun v : ℕ => v.testBit (num k t u)) h
    simp only [Nat.testBit_and,hit,Bool.true_and,diag,Nat.testBit_or,Nat.shiftLeft_eq,
      one_mul,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hh
    rcases hh with h|h
    · exact r.ne (hx.trans ((injective hi ht h).trans hy.symm))
    · have e := injective (by unfold width;omega : 2*k-i < width k) ht h
      rw [opposite hi hj,←hx,←hy] at e
      exact r.neg (by rw [←e,neg_neg])
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have b : (m &&& expanded g (tag g x)).testBit (num k t u) = true := by
      rw [Nat.testBit_and,hit,num,readMask ok.1 r ht hu hy];rfl
    simp only [scan,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with he|he
    · simp [he] at b
    exact ih b ok.2 he

theorem useCell (comp : Complete k n seed gs) (hi : i < width k) (hj : j < width k)
    (hx : x=pt k i j) (ox : N x%2=1) (lx : N x ≤ n) :
    seed.testBit (num k i j) = true ∧ scan k i j x seed gs = true := by
  have s := readSpan (i:=i) (comp j hj) (Nat.zero_le _) (by omega)
  simpa only [cell,←hx,ox,beq_self_eq_true,decide_eq_true lx,Bool.and_self,Bool.not_true,
    Bool.false_or,Bool.and_eq_true] using s

theorem point_mem (hn : n ≤ k^2) (cap : 2^62 ≤ (n+1)^p) (hx : N x^p < 2^62) :
    ∃ i j, i < width k ∧ j < width k ∧ x=pt k i j ∧ N x ≤ n := by
  have h : N x ≤ n := by
    by_contra! h
    exact (Nat.not_le.mpr hx) (cap.trans (Nat.pow_le_pow_left h p))
  have hc : (N x:ℤ) ≤ (k:ℤ)^2 := by exact_mod_cast h.trans hn
  obtain ⟨⟨hr,hr'⟩,⟨hi,hi'⟩⟩ := coord_bound x k hc (by omega)
  refine ⟨(x.re+k).toNat,(x.im+k).toNat,by unfold width;omega,by unfold width;omega,?_,h⟩
  apply Zsqrtd.ext <;> simp only [pt] <;> omega

theorem excludes (hn : n ≤ k^2) (cap : 2^62 ≤ (n+1)^p) (comp : Complete k n seed gs)
    (ok : gs.all (valid k p) = true) (r : Roots a b x y p) : False := by
  obtain ⟨i,j,hi,hj,hx,lx⟩ := point_mem hn cap r.lx
  obtain ⟨t,u,ht,hu,hy,ly⟩ := point_mem hn cap r.ly
  exact readScan r hi hj ht hu hx hy (useCell comp ht hu hy r.ny ly).1 ok
    (useCell comp hi hj hx r.nx lx).2

#print axioms excludes
end QuartSum
