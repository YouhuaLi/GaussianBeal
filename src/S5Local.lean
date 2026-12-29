/- Adapted from Conjectures.GaussianBeal.CubesEleven.Local on Goldbach. -/
import Conjectures.Erdos.Oai14Beal.CyclicPart01

/-
The loss at a ramified dyadic place can be 3/2 instead of 1.
The half-unit shift in the contact below keeps the same slope.
Adapted from the FiberLocal argument of OpenAI/math and its port
Conjectures.Erdos.Oai14Beal.CyclicPart01.
SPDX-License-Identifier: Apache-2.0
-/
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Cubes335
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

def tax (p : ℕ) : ℝ := (if p = 2 then 1 else 0) + hex.vd p

lemma tax_nn (p : ℕ) : 0 ≤ tax p := by
  unfold tax
  split <;> linarith [hex.vd_nonneg p]

lemma tax_le (p : ℕ) : tax p ≤ 1 := by
  by_cases h : p = 2
  · norm_num [tax,h,vd,wild,n]
  · simpa [tax,h] using hex.vd_le p

section
variable {p : Nat.Primes} {x y z : PadicAlgCl p.val} {t u v g : ℝ}

structure Side (p : Nat.Primes) (x : PadicAlgCl p.val) (t : ℝ) : Prop where
  deep : t = 0 ∨ (if p.val = 2 then (t=2.5 ∨ 5≤t) else if p.val=3 then 3.5 ≤ t else 5 ≤ t)
  jet : JExact x t (t - (if p.val = 2 then 3/2 else 1))
  unit : t = 0 → JExact x 0 (-tax p.val)

lemma Side.neg (h : Side p x t) : Side p (-x) t :=
  ⟨h.deep,h.jet.neg,fun e => (h.unit e).neg⟩

lemma Side.big (h : Side p x t) : t = 0 ∨ 2.5 ≤ t :=
  h.deep.imp_right fun e => by split_ifs at e <;> first | linarith | rcases e with ee|ee <;> linarith

lemma Side.nn (h : Side p x t) : 0 ≤ t := by
  rcases h.big with h|h <;> linarith


lemma Side.ordinary (h : Side p x t) (hp : p.val ≠ 2) :
    four.Pays x t (tax p.val) := by
  have j := h.jet
  simp only [hp, ↓reduceIte] at j
  refine ⟨h.nn,j,?_⟩
  rcases h.deep with e|e
  · simpa [e] using h.unit e
  · rw [ite_eq_right hp] at e
    apply j.mono
    norm_num [d,k,Fiber.s,n]
    split at e
    · rename_i hp3
      norm_num [tax,hp3,vd,wild,n]
      linarith
    · linarith [tax_nn p.val]

structure Ticket (p : Nat.Primes) (x y : PadicAlgCl p.val) (g : ℝ) : Prop where
  pad : ∀ a b : PadicAlgCl p.val, a^four.k = x → b^four.k = y → four.s.padMin a b = 0
  gain : ∀ r : PadicAlgCl p.val, r^four.k = x/y →
    ∃ a b, four.s.Local p four.q r a ∧ four.s.Local p four.q (four.mate r) b ∧
      2 * (g - four.loss p.val) ≤ a+b

private lemma dyad_off (hp : p.val = 2) (a : Side p x u) (b : Side p y v)
    (cop : min u v = 0) {r : PadicAlgCl p.val} (eq : r^four.k = x/y) :
    four.s.Local p four.q r (-2) := by
  change r^2 = x/y at eq
  have inactive (D : ℝ) (h : JExact (r^2) (u-v) (u-v-D)) (hd : 0 ≤ D)
      (le : D ≤ 1 + |u-v| / 4) : four.s.Local p four.q r (-2) := by
    have hv : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by
      simpa [hp] using (VExact.two (p:=p.val))
    have j := h.of_pow hv
    rw [sub_sub] at j
    refine .inactive j (by linarith) ?_
    norm_num [Fiber.s,n,vd,wild,hp,abs_div]
    linarith
  have htax : tax p.val = 1 := by norm_num [tax,vd,wild,n,hp]
  rcases a.big with ha|ha
  · rcases b.big with hb|hb
    · apply inactive 1 _ (by norm_num) (by linarith [abs_nonneg (u-v)])
      rw [eq,ha,hb]
      have ja := a.unit ha
      have jb := b.unit hb
      rw [htax, ← zero_sub] at ja jb
      exact ja.div_loss jb
    · apply inactive (3/2) _ (by norm_num) (by linarith [neg_le_abs (u-v)])
      rw [eq]
      simpa only [hp,↓reduceIte] using (a.jet.div_loss b.jet)
  · have hv : v = 0 := by rcases min_choice u v with h|h <;> linarith
    apply inactive (3/2) _ (by norm_num) (by linarith [le_abs_self (u-v)])
    rw [eq]
    simpa only [hp,↓reduceIte] using (a.jet.div_loss b.jet)

private lemma dyad_peel (hp : p.val = 2) {r : PadicAlgCl p.val}
    (h : JBound (r^2 - 1) (t-1/2) (t-1/2-1)) (ht : 5 ≤ t)
    (hl : ‖r-1‖ ≤ ‖r+1‖) : JBound (r-1) (t-1/2-1) (t-1/2-1-1) := by
  have hv : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa [hp] using (VExact.two (p:=p.val))
  have hle : ‖(2:PadicAlgCl p.val)‖ ≤ ‖r+1‖ := by
    rw [show (2:PadicAlgCl p.val) = r+1-(r-1) by ring, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg,max_eq_left hl]
  refine h.peel_one (by simpa using hv) le_rfl ?_ (by linarith)
  apply hv.cancel_left
  rw [add_sub_cancel]
  apply h.val.of_norm_le
  rw [show r^2-1=(r+1)*(r-1) by ring, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)


private lemma dyad_active (hp : p.val = 2) (hc : four.Valid 5 0.56758)
    {r : PadicAlgCl p.val} (h : JBound (r^2-1) (t-1/2) (t-1/2-1))
    (ht : 5 ≤ t) :
    ∃ a b, four.s.Local p four.q r a ∧ four.s.Local p four.q (-r) b ∧
      2 * (0.56758*t - 2.42) ≤ a+b := by
  let G (b : Bool) := 2*four.s.vf p.val b+(t-4.5)*four.unitGain 5 b
  have good (b : Bool) (r : PadicAlgCl p.val)
      (j : JBound (r-ε b) (t-1/2-1) (t-1/2-1-1)) :
      four.s.Local p four.q r (G b) := by
    refine Local.scaled b (t-4.5) ((5-1)/5) (four.unitGain 5 b) j ?_
      (by linarith) (by norm_num) (by norm_num) ?_ ?_ le_rfl le_rfl
    all_goals cases b <;> norm_num [depth,vf,Fiber.s,n,vd,wild,hp] <;> linarith
  have total : 2 * (0.56758*t - 2.42) ≤ G true + G false := by
    have gain : 2*0.56758 ≤ four.unitGain 5 true + four.unitGain 5 false := hc.tame
    have hv : 2*four.s.vf p.val true+2*four.s.vf p.val false=3 := by
      norm_num [vf,Fiber.s,n,vd,wild,hp]
    unfold G
    linarith only [hv,mul_le_mul_of_nonneg_left gain (show 0 ≤ t-4.5 by linarith)]
  rcases le_total ‖r-1‖ ‖r+1‖ with hl|hl
  · have e := dyad_peel hp h ht hl
    exact ⟨_, _, good true r e,
      good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), total⟩
  · have e := dyad_peel hp (r := -r) (by rwa [neg_sq]) ht (by
      rw [show -r-1=-(r+1) by ring, show -r+1=-(r-1) by ring, norm_neg,norm_neg]
      exact hl)
    rw [add_comm (G true)] at total
    exact ⟨_, _, good false r (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg),
      good true (-r) e, total⟩



def cost3 (_ : ℕ) : ℝ := 1/2
def fee (k p : ℕ) := (if p = 2 then (1.42:ℝ) else 0) +
  (if p = 3 then cost3 k else 0)

private lemma near3 (hp : p.val = 3) (hc : four.Valid 5 0.56758)
    (a : Side p x u) (b : Side p y v) (cop : min u v = 0) (c : Side p (x-y) t)
    (ht : 3.5 ≤ t) (k : ℕ) {r : PadicAlgCl p.val} (hr : r^four.k = x/y) :
    ∃ g h, four.s.Local p four.q r g ∧ four.s.Local p four.q (four.mate r) h ∧
      2 * (0.56758*t-fee k p.val-four.loss p.val) ≤ g+h := by
  have hp2 : p.val ≠ 2 := by omega
  have vz : v = 0 := by
    by_cases eq : u = v
    · rwa [eq,min_self] at cop
    have he := a.jet.val.sub_of_ne b.jet.val eq
    rw [cop] at he
    linarith [c.jet.val.unique he]
  have close := (c.ordinary hp2).one.div_loss (b.ordinary hp2).one
  rw [sub_div,div_self b.jet.val.ne,vz,sub_zero] at close

  have two := VExact.two (p:=p.val)
  rw [ite_eq_right hp2] at two
  rw [←hr] at close
  change JExact (r^2-1) t (t-1) at close
  let G (b : Bool) := (t-0.5)*four.unitGain 5 b
  have good (b : Bool) (s : PadicAlgCl p.val) (j : JExact (s-ε b) t (t-1)) :
      four.s.Local p four.q s (G b) := by
    refine Local.scaled b (t-0.5) ((5-1)/5) (four.unitGain 5 b) j.bound ?_
      (by linarith) (by norm_num) (by norm_num) ?_ ?_ le_rfl ?_
    all_goals cases b <;> norm_num [G,depth,vf,Fiber.s,n,vd,wild,hp] <;> linarith
  have pay : 2 * (0.56758*t-fee k p.val-four.loss p.val) ≤ G true+G false := by
    have gain : 2*0.56758 ≤ four.unitGain 5 true + four.unitGain 5 false := hc.tame
    norm_num [G,fee,cost3,loss,Fiber.s,n,vd,wild,hp]
    linarith only [mul_le_mul_of_nonneg_left gain (show 0≤ t-0.5 by linarith)]
  rcases close.peel_sq_one two (by linarith) (by linarith) with ⟨e,_⟩|⟨e,_⟩
  · rw [sub_zero] at e
    exact ⟨_,_,good true r e,good false (-r) (by simpa [ε,sub_eq_add_neg,add_comm] using e.neg),pay⟩
  rw [sub_zero] at e
  rw [add_comm (G true)] at pay
  exact ⟨_,_,good false r (by simpa [ε,sub_eq_add_neg] using e),
    good true (-r) (by simpa [ε,sub_eq_add_neg,add_comm] using e.neg),pay⟩

lemma ticket (k : ℕ) (hc : four.Valid 5 0.56758)
    (a : Side p x u) (b : Side p y v) (cop : min u v = 0) (c : Side p (x-y) t)
    (_special : p.val = 3 → k = 1 → 3.5 ≤ t ∨ 3.5 ≤ u ∨ 3.5 ≤ v) :
    Ticket p x y (0.56758*t-fee k p.val) := by
  constructor
  · rintro A B e f
    have hA : VExact p.val (A^four.k) u := e.symm ▸ a.jet.val
    have hB : VExact p.val (B^four.k) v := f.symm ▸ b.jet.val
    rw [Shape.padMin,(hA.of_pow four.k_pos.ne').padVal,(hB.of_pow four.k_pos.ne').padVal,
      min_div_div_right (Nat.cast_nonneg _),cop,zero_div,mul_zero]
  intro r hr
  by_cases hp : p.val = 2
  · have el : four.loss p.val = 1 := by norm_num [loss,Fiber.s,vd,wild,n,hp]

    have et : fee k p.val = 1.42 := by norm_num [fee,hp]
    rw [el,et,sub_sub,show (1.42:ℝ)+1=2.42 by norm_num]
    rcases c.deep with h0|ht
    · refine ⟨_,_,dyad_off hp a b cop hr,dyad_off hp a b cop ((four.mate_pow r).trans hr),?_⟩
      norm_num [h0]
    rw [ite_eq_left hp] at ht
    have ht' : 2.5 ≤ t := by rcases ht with h|h <;> linarith
    have vy : v = 0 := by
      by_cases eq : u = v
      · rwa [eq,min_self] at cop
      have he := a.jet.val.sub_of_ne b.jet.val eq
      rw [cop] at he
      linarith [c.jet.val.unique he]
    have close := c.jet.div_loss b.jet
    rw [sub_div,div_self b.jet.val.ne,vy,sub_zero,ite_eq_left hp,←hr] at close
    rcases ht with e|ht
    · have unit : JExact (r^2) 0 0 := by
        have h := JExact.one.add_of_lt close.bound (by linarith)
        rw [add_sub_cancel,min_eq_left (by linarith : (0:ℝ)≤t-3/2)] at h
        exact h
      have hv : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by
        simpa [hp] using (VExact.two (p:=p.val))
      have rt := (show JExact (r^2) 0 (0-0) from by simpa using unit).of_pow hv
      norm_num at rt
      have off : ∀ s : PadicAlgCl p.val, JExact s 0 (-1) → four.s.Local p four.q s (-1) := by
        intro s rs
        refine .inactive (D:=1) (m:=0) (by simpa using rs) (by norm_num) ?_
        norm_num [Fiber.s,n,vd,wild,hp]
      exact ⟨_,_,off r rt,off (-r) rt.neg,by linarith⟩
    apply dyad_active hp hc _ ht
    exact close.bound.mono (by linarith) (by linarith)
  by_cases hp3 : p.val = 3
  · have gap : t = 0 ∨ 3.5 ≤ t := by simpa [hp3] using c.deep
    rcases gap with h|h
    · have inp : four.Input 5 0.56758 x y (0.56758*t-fee k p.val) := by
        refine .mk (a.ordinary hp) (b.ordinary hp) cop (c.ordinary hp).one (.inl h) (tax_nn _) ?_
        norm_num [tax,fee,cost3,hp3,vd,wild,n]
      exact inp.gain hc hr
    · exact near3 hp3 hc a b cop c h k hr
  have inp : four.Input 5 0.56758 x y (0.56758*t-fee k p.val) := by
    refine .mk (a.ordinary hp) (b.ordinary hp) cop (c.ordinary hp).one ?_ (tax_nn _) ?_
    · simpa [hp,hp3] using c.deep
    · norm_num [tax,fee,hp,hp3,vd,wild,n]
  exact inp.gain hc hr

#print axioms ticket
end
end Cubes335
