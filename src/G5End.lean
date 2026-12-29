import G5Rectangle
noncomputable section
namespace GB33.Golden
open Grid335 Sieve335
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
variable {r s : G}

theorem last_check {c0 c1 c2 c3 c4 c5 c6 c7 : Table}
    (ok0 : ready c0)
    (ok1 : ready c1)
    (ok2 : ready c2)
    (ok3 : ready c3)
    (ok4 : ready c4)
    (ok5 : ready c5)
    (ok6 : ready c6)
    (ok7 : ready c7)
    (cleared : ∀ a b : ℕ, a<264 → b<264 → testPair c0 c1 c2 c3 c4 c5 c6 c7 a b=true)
    (t0 : Targets r s) : False := by
  obtain ⟨r,s,a,b,x,y,u,v,t,ha,hb,hx,hy,non,small,ra,rb,su,sv,ps⟩ := rectangle t0
  have chk := cleared a b ha hb
  rw [testPair,beq_eq_false_iff_ne.mpr non,decide_eq_false (not_lt_of_ge small),Bool.false_or,
    Bool.false_or] at chk
  have scr := List.all_eq_true.mp chk (u,v) ps
  have inside : floorS.testBit (x+1205*y)=true :=
    repeat_on (m:=2^258-1) (step:=1205) (i:=x) (j:=y) (n:=258)
      (by rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true hx) hy
  have b0 := project c0 ok0 t hx hy ra rb su sv
  have b1 := project c1 ok1 t hx hy ra rb su sv
  have b2 := project c2 ok2 t hx hy ra rb su sv
  have b3 := project c3 ok3 t hx hy ra rb su sv
  have b4 := project c4 ok4 t hx hy ra rb su sv
  have b5 := project c5 ok5 t hx hy ra rb su sv
  have b6 := project c6 ok6 t hx hy ra rb su sv
  have b7 := project c7 ok7 t hx hy ra rb su sv

  exact screen_absurd inside b0 b1 b2 b3 b4 b5 b6 b7 scr
end GB33.Golden
