import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private def section9 (b r s : G) (m n : ℕ) :=
  (((series r s).drop m).take n).all fun v => (disk r s).all (cell b r s v)

private def rest9 (b r s : G) (m : ℕ) :=
  ((series r s).drop m).all fun v => (disk r s).all (cell b r s v)

private theorem glue9 (b r s : G) (m n : ℕ)
    (h : section9 b r s m n = true) (tail : rest9 b r s (m+n) = true) :
    rest9 b r s m = true := by
  unfold section9 at h
  unfold rest9 at tail ⊢
  have e := List.take_append_drop n ((series r s).drop m)
  rw [← e,List.all_append,List.drop_drop,h,tail] <;> rfl

private theorem fromZero9 (b r s : G) (h : rest9 b r s 0 = true) : group b r s=true := by
  simpa only [rest9,List.drop_zero,group] using h

private theorem slice18_0 : rest9 ⟨4,1⟩ ⟨4,1⟩ ⟨1,0⟩ 0 = true := by decide +kernel
theorem axis18 : group ⟨4,1⟩ ⟨4,1⟩ ⟨1,0⟩ = true := by
  apply fromZero9
  exact slice18_0

private theorem slice19_0 : section9 ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ 0 30 = true := by decide +kernel
private theorem slice19_30 : section9 ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ 30 30 = true := by decide +kernel
private theorem slice19_60 : section9 ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ 60 30 = true := by decide +kernel
private theorem slice19_90 : section9 ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ 90 30 = true := by decide +kernel
private theorem slice19_120 : section9 ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ 120 30 = true := by decide +kernel
private theorem slice19_150 : section9 ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ 150 30 = true := by decide +kernel
private theorem slice19_180 : rest9 ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ 180 = true := by decide +kernel
theorem axis19 : group ⟨4,2⟩ ⟨1,1⟩ ⟨2,1⟩ = true := by
  apply fromZero9
  refine glue9 _ _ _ 0 30 slice19_0 ?_
  refine glue9 _ _ _ 30 30 slice19_30 ?_
  refine glue9 _ _ _ 60 30 slice19_60 ?_
  refine glue9 _ _ _ 90 30 slice19_90 ?_
  refine glue9 _ _ _ 120 30 slice19_120 ?_
  refine glue9 _ _ _ 150 30 slice19_150 ?_
  exact slice19_180

end FourthEleven.Axis
