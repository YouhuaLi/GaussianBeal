import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private def section1 (b r s : G) (m n : ℕ) :=
  (((series r s).drop m).take n).all fun v => (disk r s).all (cell b r s v)

private def rest1 (b r s : G) (m : ℕ) :=
  ((series r s).drop m).all fun v => (disk r s).all (cell b r s v)

private theorem glue1 (b r s : G) (m n : ℕ)
    (h : section1 b r s m n = true) (tail : rest1 b r s (m+n) = true) :
    rest1 b r s m = true := by
  unfold section1 at h
  unfold rest1 at tail ⊢
  have e := List.take_append_drop n ((series r s).drop m)
  rw [← e,List.all_append,List.drop_drop,h,tail] <;> rfl

private theorem fromZero1 (b r s : G) (h : rest1 b r s 0 = true) : group b r s=true := by
  simpa only [rest1,List.drop_zero,group] using h

private theorem slice2_0 : section1 ⟨1,2⟩ ⟨1,2⟩ ⟨1,0⟩ 0 22 = true := by decide +kernel
private theorem slice2_22 : rest1 ⟨1,2⟩ ⟨1,2⟩ ⟨1,0⟩ 22 = true := by decide +kernel
theorem axis2 : group ⟨1,2⟩ ⟨1,2⟩ ⟨1,0⟩ = true := by
  apply fromZero1
  refine glue1 _ _ _ 0 22 slice2_0 ?_
  exact slice2_22

private theorem slice3_0 : section1 ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ 0 30 = true := by decide +kernel
private theorem slice3_30 : section1 ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ 30 30 = true := by decide +kernel
private theorem slice3_60 : section1 ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ 60 30 = true := by decide +kernel
private theorem slice3_90 : section1 ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ 90 30 = true := by decide +kernel
private theorem slice3_120 : section1 ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ 120 30 = true := by decide +kernel
private theorem slice3_150 : section1 ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ 150 30 = true := by decide +kernel
private theorem slice3_180 : rest1 ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ 180 = true := by decide +kernel
theorem axis3 : group ⟨1,3⟩ ⟨1,1⟩ ⟨2,1⟩ = true := by
  apply fromZero1
  refine glue1 _ _ _ 0 30 slice3_0 ?_
  refine glue1 _ _ _ 30 30 slice3_30 ?_
  refine glue1 _ _ _ 60 30 slice3_60 ?_
  refine glue1 _ _ _ 90 30 slice3_90 ?_
  refine glue1 _ _ _ 120 30 slice3_120 ?_
  refine glue1 _ _ _ 150 30 slice3_150 ?_
  exact slice3_180

end FourthEleven.Axis
