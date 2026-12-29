import GBReduction
import Mathlib.Tactic.Tauto
namespace GaussianBeal
theorem helenius_exists : Counterexample left right ram 3 3 4 :=
  counterexample_iff.mpr example_solution
end GaussianBeal
namespace GaussianBeal.Inventory
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 12000000

abbrev Entry := G × G × G × ℕ × ℕ × ℕ

def roots : List G := [ram,-ram,⟨1,-1⟩,⟨-1,1⟩]
def pairs : List (G × G) := [(left,right),(right,left)]

def instances (u v w : G) : List Entry :=
  [(u,v,w,3,3,4),(-u,w,v,3,4,3),(w,-u,v,4,3,3)]

def entries : List Entry :=
  pairs.flatMap fun p => roots.flatMap fun w => instances p.1 p.2 w

theorem complete_count : entries.Nodup ∧ entries.length = 24 := by
  decide +kernel

lemma roots_iff {c : G} : c ∈ roots ↔ N c=2 := by
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> decide
  exact fun h => (norm_two h).1

lemma pairs_iff {a b : G} : (a,b) ∈ pairs ↔ Pair a b := by
  simp [pairs,Pair]

theorem mem_iff {a b c : G} {x y z : ℕ} :
    (a,b,c,x,y,z) ∈ entries ↔ Helenius a b c x y z := by
  constructor
  · intro m
    obtain ⟨⟨u,v⟩,hp,h⟩ := List.mem_flatMap.mp m
    obtain ⟨w,hw,mv⟩ := List.mem_flatMap.mp h
    have p := pairs_iff.mp hp
    have r := roots_iff.mp hw
    simp only [instances,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mv
    rcases mv with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact .inl ⟨rfl,rfl,rfl,p,r⟩
    · exact .inr (.inl ⟨rfl,rfl,rfl,by simpa using p,r⟩)
    exact .inr (.inr ⟨rfl,rfl,rfl,by simpa using p,r⟩)
  rintro (⟨rfl,rfl,rfl,hp,hw⟩|⟨rfl,rfl,rfl,hp,hw⟩|⟨rfl,rfl,rfl,hp,hw⟩)
  · exact List.mem_flatMap.mpr ⟨(a,b),pairs_iff.mpr hp,
      List.mem_flatMap.mpr ⟨c,roots_iff.mpr hw,by simp [instances]⟩⟩
  · exact List.mem_flatMap.mpr ⟨(-a,c),pairs_iff.mpr hp,
      List.mem_flatMap.mpr ⟨b,roots_iff.mpr hw,by simp [instances]⟩⟩
  exact List.mem_flatMap.mpr ⟨(-b,c),pairs_iff.mpr hp,
    List.mem_flatMap.mpr ⟨a,roots_iff.mpr hw,by simp [instances]⟩⟩

theorem every_entry {a b c : G} {x y z : ℕ} (m : (a,b,c,x,y,z) ∈ entries) :
    Counterexample a b c x y z :=
  (mem_iff.mp m).counterexample

#print axioms complete_count
#print axioms mem_iff
#print axioms every_entry
end GaussianBeal.Inventory


namespace GaussianBeal.HeleniusOrbit
open Inventory
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def origin : Entry := (left,right,ram,3,3,4)

def inFamily : Entry → Prop
  | (a,b,c,x,y,z) => Helenius a b c x y z

def valid : Entry → Prop
  | (a,b,c,x,y,z) => Counterexample a b c x y z

inductive Related : Entry → Entry → Prop
  | refl (e : Entry) : Related e e
  | symm {e f : Entry} : Related e f → Related f e
  | trans {e f g : Entry} : Related e f → Related f g → Related e g
  | swap (a b c : G) (x y z : ℕ) : Related (a,b,c,x,y,z) (b,a,c,y,x,z)
  | move (a b c : G) (y z : ℕ) : Related (a,b,c,3,y,z) (-a,c,b,3,z,y)
  | fourth (a b c u : G) (x y : ℕ) : N u=1 → Related (a,b,c,x,y,4) (a,b,u*c,x,y,4)

lemma pair_flip {a b : G} (h : Pair a b) : Pair b a := by
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact .inr ⟨y,x⟩
  exact .inl ⟨y,x⟩

lemma family_swap {a b c : G} {x y z : ℕ} (h : Helenius a b c x y z) :
    Helenius b a c y x z := by
  rcases h with ⟨r,s,t,p,n⟩|⟨r,s,t,p,n⟩|⟨r,s,t,p,n⟩
  · exact .inl ⟨s,r,t,pair_flip p,n⟩
  · exact .inr (.inr ⟨r,s,t,p,n⟩)
  exact .inr (.inl ⟨r,s,t,p,n⟩)

theorem Related.preserves {e f : Entry} (h : Related e f) : inFamily e ↔ inFamily f := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r
  | swap a b c x y z => exact ⟨family_swap,family_swap⟩
  | move a b c y z =>
    simp [inFamily,Helenius,neg_neg]
    tauto
  | fourth a b c u x y hu =>
    simp [inFamily,Helenius,N_mul,hu]

lemma unit_lift {c : G} (hc : N c = 2) : ∃ u : G, N u=1 ∧ u*ram=c := by
  rcases (norm_two hc).1 with rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨-1,by decide,by decide⟩
  · exact ⟨⟨0,-1⟩,by decide,by decide⟩
  exact ⟨⟨0,1⟩,by decide,by decide⟩

lemma canonical {a b c : G} (p : Pair a b) (h : N c=2) :
    Related origin (a,b,c,3,3,4) := by
  obtain ⟨u,hu,rfl⟩ := unit_lift h
  have t : Related origin (a,b,ram,3,3,4) := by
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .refl _
    exact .swap left right ram 3 3 4
  exact t.trans (.fourth a b ram u 3 3 hu)

theorem orbit_iff (e : Entry) : inFamily e ↔ Related origin e := by
  constructor
  · rcases e with ⟨a,b,c,x,y,z⟩
    change Helenius a b c x y z → _
    rintro (⟨rfl,rfl,rfl,p,n⟩|⟨rfl,rfl,rfl,p,n⟩|⟨rfl,rfl,rfl,p,n⟩)
    · exact canonical p n
    · simpa only [neg_neg] using (canonical p n).trans (.move (-a) c b 3 4)
    have m := (canonical p n).trans (.move (-b) c a 3 4)
    rw [neg_neg] at m
    exact m.trans (.swap b a c 3 4 3)
  intro he
  have h : inFamily origin := by
    change Helenius left right ram 3 3 4
    exact .inl ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl⟩,by decide⟩
  exact he.preserves.mp h

abbrev Witness := {e : Entry // valid e}

lemma valid_iff (h : Classification) (e : Entry) : valid e ↔ e ∈ entries := by
  rcases e with ⟨a,b,c,x,y,z⟩
  exact (h a b c x y z).trans mem_iff.symm

def index (h : Classification) (i : Fin entries.length) : Witness :=
  ⟨entries.get i,(valid_iff h _).mpr (List.get_mem entries i)⟩

theorem enumerate (h : Classification) : Nonempty (Fin 24 ≃ Witness) := by
  have b : Function.Bijective (index h) := by
    constructor
    · intro i j he
      have v : entries.get i = entries.get j := congrArg Subtype.val he
      exact (List.nodup_iff_injective_get.mp complete_count.1) v
    rintro ⟨e,he⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((valid_iff h e).mp he)
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨(finCongr complete_count.2.symm).trans (Equiv.ofBijective _ b)⟩

def symmetries : Setoid Witness where
  r a b := Related a.val b.val
  iseqv := ⟨fun a => .refl a.val,fun r => Related.symm r,fun r s => Related.trans r s⟩

def OneOrbit : Prop := Nonempty (Unique (Quotient symmetries))

theorem one_of_classification (h : Classification) : OneOrbit := by
  let e : Witness := ⟨origin,helenius_exists⟩
  refine ⟨{ default := Quotient.mk symmetries e, uniq := ?_ }⟩
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨⟨a,b,c,x,y,z⟩,hc⟩
  have hm : inFamily (a,b,c,x,y,z) := (h a b c x y z).mp hc
  apply Quotient.sound
  exact ((orbit_iff _).mp hm).symm

theorem classification_of_one : OneOrbit → Classification := by
  rintro ⟨h⟩ a b c x y z
  refine ⟨?_,Helenius.counterexample⟩
  intro hc
  let e : Witness := ⟨origin,helenius_exists⟩
  let w : Witness := ⟨(a,b,c,x,y,z),hc⟩
  have eq : Quotient.mk symmetries e = Quotient.mk symmetries w :=
    (h.uniq _).trans (h.uniq _).symm
  have rel : Related origin (a,b,c,x,y,z) := Quotient.exact eq
  exact (orbit_iff _).mpr rel

theorem one_iff : OneOrbit ↔ Classification :=
  ⟨classification_of_one,one_of_classification⟩

#print axioms one_iff
#print axioms orbit_iff
#print axioms enumerate
#print axioms one_of_classification
end GaussianBeal.HeleniusOrbit
