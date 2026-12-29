import IsoDown

noncomputable section
namespace GB355.Isogeny
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2400
structure Qx where
  a : G
  b : G
deriving DecidableEq

def Qx.val (q : Qx) : K := g q.a/g q.b
def Qx.valid (q : Qx) (x : K) : Prop := q.b≠0 ∧ x=q.val
def listed (qs : List Qx) (x : K) : Prop := ∃ q ∈ qs, q.valid x

def Qx.jump (k : G) (q : Qx) : Qx :=
  let u := q.a^3+4*k*q.b^3
  let v := q.a^2*q.b
  ⟨u^3-108*k*v^3,9*u^2*v⟩

def start : Case → List Qx
  | .plain => [⟨⟨-105,0⟩,⟨1,0⟩⟩,⟨⟨-32,-236⟩,⟨1,0⟩⟩,⟨⟨-32,236⟩,⟨1,0⟩⟩,⟨⟨-8,-4⟩,⟨1,0⟩⟩,⟨⟨-8,4⟩,⟨1,0⟩⟩,⟨⟨-4,0⟩,⟨1,0⟩⟩,⟨⟨12,-6⟩,⟨1,0⟩⟩,⟨⟨12,6⟩,⟨1,0⟩⟩,⟨⟨20,0⟩,⟨1,0⟩⟩,⟨⟨20,88⟩,⟨-3,4⟩⟩,⟨⟨-20,88⟩,⟨3,4⟩⟩,⟨⟨-95,0⟩,⟨9,0⟩⟩]
  | .both => [⟨⟨-4,0⟩,⟨1,0⟩⟩,⟨⟨1,0⟩,⟨1,0⟩⟩,⟨⟨4,0⟩,⟨1,0⟩⟩,⟨⟨44,0⟩,⟨1,0⟩⟩]
  | .split => [⟨⟨-20,-8⟩,⟨1,0⟩⟩,⟨⟨-8,4⟩,⟨1,0⟩⟩]

def Covered (j : Case) (h : ℕ) (qs : List Qx) : Prop :=
  ∀ {x y : K}, On (g j.k) x y → Bound j.c x (2^h) → listed qs x

variable {j : Case} {x y z t : K} {q : Qx} {s : Seed} {a b : G}
theorem Qx.jumps (p : On (g j.k) x y) (h : q.valid x) :
    (q.jump j.k).valid (trip (g j.k) x) := by
  obtain ⟨nb,rfl⟩ := h
  have na : q.a≠0 := fun t => first_ne p (by rw [Qx.val,t,map_zero,zero_div])
  let u := q.a^3+4*j.k*q.b^3
  let v := q.a^2*q.b
  have nv : v≠0 := mul_ne_zero (pow_ne_zero _ na) nb
  have f : phi (g j.k) q.val=g u/g v := by
    simpa only [map_one,div_one,one_mul,Qx.val,u,v] using phi_eq na nb j.k 1 (by decide)
  have nu : u≠0 := fun t => phi_ne p (by rw [f,t,map_zero,zero_div])
  have w := phi_eq nu nv j.dual 9 (by decide)
  rw [←f,j.dual_eq,map_ofNat,show u^3+4*j.dual*v^3=u^3-108*j.k*v^3 by
    unfold Case.dual;ring] at w
  exact ⟨mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ nu)) nv,w⟩

def Test (j : Case) (y : K) (a b : G) := ∃ v : K,
  y=10*g j.δ*(1+v^2) ∧ v*g (a+b)=g (a-b)

theorem divisors {r u : G} (n : r≠0) (e : u*(a+b)=r*(a-b))
    (h : r+u∣r-u ∨ r-u∣r+u) : a∣b ∨ b∣a := by
  have t : 2*r≠0 := mul_ne_zero (by decide) n
  rcases h with ⟨m,f⟩|⟨m,f⟩
  · exact .inl ⟨m,mul_left_cancel₀ t (by linear_combination (a+b)*f+(1+m)*e)⟩
  exact .inr ⟨m,mul_left_cancel₀ t (by linear_combination (a+b)*f-(1+m)*e)⟩


def Final (j : Case) : Prop :=
  ∀ {x y : K} {a b : G}, On (g j.k) x y → Bound j.c x (2^900) → Test j y a b → a∣b ∨ b∣a

#print axioms Qx.jumps
end GB355.Isogeny
