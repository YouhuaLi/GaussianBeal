import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private def section10 (b r s : G) (m n : ℕ) :=
  (((series r s).drop m).take n).all fun v => (disk r s).all (cell b r s v)

private def rest10 (b r s : G) (m : ℕ) :=
  ((series r s).drop m).all fun v => (disk r s).all (cell b r s v)

private theorem glue10 (b r s : G) (m n : ℕ)
    (h : section10 b r s m n = true) (tail : rest10 b r s (m+n) = true) :
    rest10 b r s m = true := by
  unfold section10 at h
  unfold rest10 at tail ⊢
  have e := List.take_append_drop n ((series r s).drop m)
  rw [← e,List.all_append,List.drop_drop,h,tail] <;> rfl

private theorem fromZero10 (b r s : G) (h : rest10 b r s 0 = true) : group b r s=true := by
  simpa only [rest10,List.drop_zero,group] using h

private theorem slice20_0 : section10 ⟨4,3⟩ ⟨1,2⟩ ⟨1,0⟩ 0 22 = true := by decide +kernel
private theorem slice20_22 : rest10 ⟨4,3⟩ ⟨1,2⟩ ⟨1,0⟩ 22 = true := by decide +kernel
theorem axis20 : group ⟨4,3⟩ ⟨1,2⟩ ⟨1,0⟩ = true := by
  apply fromZero10
  refine glue10 _ _ _ 0 22 slice20_0 ?_
  exact slice20_22

private theorem slice21_0 : section10 ⟨5,0⟩ ⟨1,2⟩ ⟨2,1⟩ 0 30 = true := by decide +kernel
private theorem slice21_30 : section10 ⟨5,0⟩ ⟨1,2⟩ ⟨2,1⟩ 30 30 = true := by decide +kernel
private theorem slice21_60 : section10 ⟨5,0⟩ ⟨1,2⟩ ⟨2,1⟩ 60 30 = true := by decide +kernel
private theorem slice21_90 : rest10 ⟨5,0⟩ ⟨1,2⟩ ⟨2,1⟩ 90 = true := by decide +kernel
theorem axis21 : group ⟨5,0⟩ ⟨1,2⟩ ⟨2,1⟩ = true := by
  apply fromZero10
  refine glue10 _ _ _ 0 30 slice21_0 ?_
  refine glue10 _ _ _ 30 30 slice21_30 ?_
  refine glue10 _ _ _ 60 30 slice21_60 ?_
  exact slice21_90

end FourthEleven.Axis
