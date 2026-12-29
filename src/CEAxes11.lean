import CECatalog
namespace FourthEleven.Axis
set_option maxRecDepth 65000
set_option maxHeartbeats 25000000
private def section11 (b r s : G) (m n : ℕ) :=
  (((series r s).drop m).take n).all fun v => (disk r s).all (cell b r s v)

private def rest11 (b r s : G) (m : ℕ) :=
  ((series r s).drop m).all fun v => (disk r s).all (cell b r s v)

private theorem glue11 (b r s : G) (m n : ℕ)
    (h : section11 b r s m n = true) (tail : rest11 b r s (m+n) = true) :
    rest11 b r s m = true := by
  unfold section11 at h
  unfold rest11 at tail ⊢
  have e := List.take_append_drop n ((series r s).drop m)
  rw [← e,List.all_append,List.drop_drop,h,tail] <;> rfl

private theorem fromZero11 (b r s : G) (h : rest11 b r s 0 = true) : group b r s=true := by
  simpa only [rest11,List.drop_zero,group] using h

private theorem slice22_0 : section11 ⟨5,1⟩ ⟨1,1⟩ ⟨2,3⟩ 0 30 = true := by decide +kernel
private theorem slice22_30 : section11 ⟨5,1⟩ ⟨1,1⟩ ⟨2,3⟩ 30 30 = true := by decide +kernel
private theorem slice22_60 : section11 ⟨5,1⟩ ⟨1,1⟩ ⟨2,3⟩ 60 30 = true := by decide +kernel
private theorem slice22_90 : section11 ⟨5,1⟩ ⟨1,1⟩ ⟨2,3⟩ 90 30 = true := by decide +kernel
private theorem slice22_120 : rest11 ⟨5,1⟩ ⟨1,1⟩ ⟨2,3⟩ 120 = true := by decide +kernel
theorem axis22 : group ⟨5,1⟩ ⟨1,1⟩ ⟨2,3⟩ = true := by
  apply fromZero11
  refine glue11 _ _ _ 0 30 slice22_0 ?_
  refine glue11 _ _ _ 30 30 slice22_30 ?_
  refine glue11 _ _ _ 60 30 slice22_60 ?_
  refine glue11 _ _ _ 90 30 slice22_90 ?_
  exact slice22_120

private theorem slice23_0 : rest11 ⟨5,2⟩ ⟨5,2⟩ ⟨1,0⟩ 0 = true := by decide +kernel
theorem axis23 : group ⟨5,2⟩ ⟨5,2⟩ ⟨1,0⟩ = true := by
  apply fromZero11
  exact slice23_0

end FourthEleven.Axis
