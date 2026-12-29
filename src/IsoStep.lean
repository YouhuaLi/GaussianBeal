import IsoPoints

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2400

namespace Reverse
variable {j : Case} {h d : ℕ} {x y z : K} {q r : Qx} {xs ys : List Qx}

def agree (q r : Qx) := decide (q.a*r.b=r.a*q.b)

theorem same (hq : q.valid x) (hr : r.b≠0) (eq : agree q r = true) : r.valid x := by
  refine ⟨hr,hq.2.trans ?_⟩
  apply (div_eq_div_iff (gn hq.1) (gn hr)).mpr
  rw [←map_mul,←map_mul,of_decide_eq_true eq]

inductive Choice where
  | take (i : ℕ)
  | omitBig (q : Qx) (u v : G)

def Choice.point (ys : List Qx) : Choice → Qx
  | .take i => ys.getD i ⟨0,0⟩
  | .omitBig q _ _ => q

def Choice.check (j : Case) (h : ℕ) (ys : List Qx) (t : Choice) :=
  decide ((t.point ys).b ≠ 0) &&
  match t with
  | .take i => decide (i < ys.length)
  | .omitBig q u v => decide (2^h < ht j.c q.a q.b ∧ u*q.a+v*q.b=1)

theorem Choice.den {t : Choice} (ct : t.check j h ys = true) : (t.point ys).b ≠ 0 := by
  unfold Choice.check at ct
  rw [Bool.and_eq_true] at ct
  exact of_decide_eq_true ct.1

theorem Choice.listed {t : Choice} (ct : t.check j h ys = true)
    (hx : (t.point ys).valid x) (b : Bound j.c x (2^h)) : listed ys x := by
  cases t with
  | take i =>
    have hi : i < ys.length := by
      rw [check,Bool.and_eq_true] at ct
      exact of_decide_eq_true ct.2
    refine ⟨(Choice.take i).point ys,?_,hx⟩
    rw [point,←List.getElem_eq_getD (h:=hi)]
    exact List.getElem_mem hi
  | omitBig q u v =>
    have ht : 2^h < ht j.c q.a q.b ∧ u*q.a+v*q.b=1 := by
      rw [check,Bool.and_eq_true] at ct
      exact of_decide_eq_true ct.2
    exact False.elim (ht.1.not_ge (b.min hx.1 ⟨u,v,ht.2⟩ hx.2))

def coeff (A P C : G) (q r : Qx) : Bool :=
  if A=0 then decide (P≠0 ∧ P*q.a+C*q.b=0) else
  decide (P*q.b*r.b+A*(q.a*r.b+r.a*q.b)=0 ∧ C*q.b*r.b-A*q.a*r.a=0)

theorem split_poly {A P C : G} (hq : q.b ≠ 0) (hr : r.b ≠ 0)
    (h : g A*x^2+g P*x+g C=0) (ok : coeff A P C q r = true) :
    q.valid x ∨ r.valid x := by
  unfold coeff at ok
  split at ok
  next hz =>
    obtain ⟨n,e⟩ := of_decide_eq_true ok
    have f := congrArg g e
    rw [map_add,map_mul,map_mul,map_zero] at f
    rw [hz,map_zero] at h
    left
    refine ⟨hq,(eq_div_iff (gn hq)).mpr ?_⟩
    apply mul_left_cancel₀ (gn n)
    linear_combination g q.b*h-f
  next hn =>
    obtain ⟨u,v⟩ := of_decide_eq_true ok
    have e := congrArg g u
    have f := congrArg g v
    simp only [map_mul,map_add,map_sub,map_zero] at e f
    have main : g A*((x*g q.b-g q.a)*(x*g r.b-g r.a))=0 := by
      linear_combination g q.b*g r.b*h-x*e-f
    rcases mul_eq_zero.mp ((mul_eq_zero.mp main).resolve_left (gn hn)) with h|h
    · exact .inl ⟨hq,(eq_div_iff (gn hq)).mpr (sub_eq_zero.mp h)⟩
    exact .inr ⟨hr,(eq_div_iff (gn hr)).mpr (sub_eq_zero.mp h)⟩

def paired {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => f x y && paired f xs ys

theorem paired_read {α β : Type} {f : α → β → Bool} {us : List α} {vs : List β} {a : α}
    (ok : paired f us vs = true) (ha : a∈us) : ∃ b, f a b = true := by
  induction us generalizing vs with
  | nil => simp at ha
  | cons t ts ih =>
    cases vs with
    | nil => simp [paired] at ok
    | cons z zs =>
      rw [paired,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨z,ok.1⟩
      exact ih ok.2 ha

abbrev Pair := Choice × Choice
structure Arc where
  jump : Choice
  shifts : List Pair

def translations (j : Case) (h : ℕ) (ys : List Qx) (q : Qx) (s : Seed) (t : Pair) :=
  t.1.check j h ys && t.2.check j h ys &&
  coeff (da q.a q.b s.a (s.b^2)) (db j.k q.a q.b s.a (s.b^2)) (dc j.k q.a q.b s.a (s.b^2))
    (t.1.point ys) (t.2.point ys)

def edge (j : Case) (h : ℕ) (ys : List Qx) (q : Qx) (e : Arc) :=
  e.jump.check j h ys && agree (q.jump j.k) (e.jump.point ys) &&
    paired (translations j h ys (e.jump.point ys)) (seeds j) e.shifts

theorem step {e : Arc} (b : Bound j.c x (2^h)) (ok : edge j h ys q e = true)
    (o : On (g j.k) z y) (v : q.valid z) (m : Move j x (trip (g j.k) z)) : listed ys x := by
  simp only [edge,Bool.and_eq_true] at ok
  have f := same (Qx.jumps o v) (Choice.den ok.1.1) ok.1.2
  rcases m with rfl|⟨s,hs,u⟩
  · exact Choice.listed ok.1.1 f b
  obtain ⟨t,ct⟩ := paired_read ok.2 hs
  simp only [translations,Bool.and_eq_true] at ct
  rw [B.swap,f.2,Seed.x,←map_pow] at u
  have p := root_equation f.1 (pow_ne_zero 2 (seed_constants hs).1) u
  rcases split_poly (Choice.den ct.1.1) (Choice.den ct.1.2) p ct.2 with h|h
  · exact Choice.listed ct.1.1 h b
  exact Choice.listed ct.1.2 h b

def seedsOK (j : Case) (ys : List Qx) :=
  (seeds j).all fun s => ys.any fun q => decide (q.b≠0) && agree ⟨s.a,s.b^2⟩ q

theorem larger {es : List Arc} (lo : Covered j d xs)
    (hl : permits j h d) (ok : paired (edge j h ys) xs es = true)
    (init : seedsOK j ys = true) : Covered j h ys := by
  intro x y p b
  rcases down p b hl with ⟨s,hs,rfl⟩|⟨z,t,o,v,m⟩
  · obtain ⟨q,hq,r⟩ := List.any_eq_true.mp (List.all_eq_true.mp init s hs)
    rw [Bool.and_eq_true] at r
    refine ⟨q,hq,same ?_ (of_decide_eq_true r.1) r.2⟩
    exact ⟨pow_ne_zero _ (seed_constants hs).1,by simp [Seed.x,Qx.val]⟩
  obtain ⟨q,hq,f⟩ := lo o v
  obtain ⟨e,he⟩ := paired_read ok hq
  exact step b he o f m

#print axioms larger
end Reverse
end GB355.Isogeny
