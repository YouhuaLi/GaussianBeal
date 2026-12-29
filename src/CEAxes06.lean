import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private def section6 (b r s : G) (m n : ℕ) :=
  (((series r s).drop m).take n).all fun v => (disk r s).all (cell b r s v)

private def rest6 (b r s : G) (m : ℕ) :=
  ((series r s).drop m).all fun v => (disk r s).all (cell b r s v)

private theorem glue6 (b r s : G) (m n : ℕ)
    (h : section6 b r s m n = true) (tail : rest6 b r s (m+n) = true) :
    rest6 b r s m = true := by
  unfold section6 at h
  unfold rest6 at tail ⊢
  have e := List.take_append_drop n ((series r s).drop m)
  rw [← e,List.all_append,List.drop_drop,h,tail] <;> rfl

private theorem fromZero6 (b r s : G) (h : rest6 b r s 0 = true) : group b r s=true := by
  simpa only [rest6,List.drop_zero,group] using h

private theorem slice12_0 : rest6 ⟨3,0⟩ ⟨1,0⟩ ⟨1,0⟩ 0 = true := by decide +kernel
theorem axis12 : group ⟨3,0⟩ ⟨1,0⟩ ⟨1,0⟩ = true := by
  apply fromZero6
  exact slice12_0

private theorem slice13_0 : section6 ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ 0 30 = true := by decide +kernel
private theorem slice13_30 : section6 ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ 30 30 = true := by decide +kernel
private theorem slice13_60 : section6 ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ 60 30 = true := by decide +kernel
private theorem slice13_90 : section6 ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ 90 30 = true := by decide +kernel
private theorem slice13_120 : section6 ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ 120 30 = true := by decide +kernel
private theorem slice13_150 : section6 ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ 150 30 = true := by decide +kernel
private theorem slice13_180 : rest6 ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ 180 = true := by decide +kernel
theorem axis13 : group ⟨3,1⟩ ⟨1,1⟩ ⟨1,2⟩ = true := by
  apply fromZero6
  refine glue6 _ _ _ 0 30 slice13_0 ?_
  refine glue6 _ _ _ 30 30 slice13_30 ?_
  refine glue6 _ _ _ 60 30 slice13_60 ?_
  refine glue6 _ _ _ 90 30 slice13_90 ?_
  refine glue6 _ _ _ 120 30 slice13_120 ?_
  refine glue6 _ _ _ 150 30 slice13_150 ?_
  exact slice13_180

end FourthEleven.Axis
