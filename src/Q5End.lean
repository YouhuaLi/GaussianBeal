import Q5Gather
import Q5Roll
import Q5Clear
import Q5Move
noncomputable section
namespace GB33.Quintic
open Sieve335 QuinticScan
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
variable {w : Coef} {m p : ℕ} [Fact p.Prime]

def merged (m7 m11 m13 : ℕ) (r : P) :=
  (m7 >>> offset 7 3 r) &&& zone5 &&& (m11 >>> offset 11 3 r) &&& (m13 >>> offset 13 6 r)

theorem empty_if {m7 m11 m13 : ℕ} (rule : ∀ x y z, x∈more4 → y∈more9 → z∈more5 →
    let r := origin (start x y z)
    direct r (merged m7 m11 m13 r) 8=true) (g7 : projective m7 7=true) (g11 : projective m11 11=true)
    (g13 : projective m13 13=true) (l7 : aligned m7 7) (l11 : aligned m11 11)
    (l13 : aligned m13 13) (b : InBox w) (h : Necessary (output w)) : False := by
  obtain ⟨v,bv,hv,f⟩ := orient b h
  have h0 := rule _ _ _ f (ninth_at hv) (fifth_at hv)
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,x,y,z,t,u,hr,hk⟩ := find_cell bv
  have h1 : (merged m7 m11 m13 (x,y,z,t,u)).testBit (pos a b c d e)=true := by
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
    have j7 := hit_shadow (p:=7) (q:=3) (by decide) (by decide) (by rfl) g7 l7 hv ha hb hc hd he hk
    have j11 := hit_shadow (p:=11) (q:=3) (by decide) (by decide) (by rfl) g11 l11 hv ha hb hc hd he hk
    have j13 := hit_shadow (p:=13) (q:=6) (by decide) (by decide) (by rfl) g13 l13 hv ha hb hc hd he hk
    simp only [merged,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨j7,inside ha hb hc hd he⟩,j11⟩,j13⟩
  simp only [hr] at h0
  have j := clear_at (i:=pos a b c d e) (z:=(x,y,z,t,u)) (v:=merged m7 m11 m13 (x,y,z,t,u)) (n:=8) h0 h1
  rw [lifted ha hb hc hd,←hk,exact_of hv] at j
  contradiction
end GB33.Quintic
