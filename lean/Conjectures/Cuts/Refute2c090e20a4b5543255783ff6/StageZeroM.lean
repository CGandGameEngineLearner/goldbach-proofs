import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.StageZero

namespace OA09Search

/- The zero-cost choices for 17 and 27 leave a large family of extensions.
Separate the zero-cost case at 20 before checking each block. -/
private def base27 : Out := (0,57699246708514109949935069160402962111491388227251393926744917204438876160,742302527606914915767324341275931010815326762307682304)

private def finish20 (u : Out) : Bool :=
  (memo3Key (6-u.1)).all
    (fun v => fastKnown (merge base17 (merge base27 (merge u v))))

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem low20 : (out20.take 93).all finish20 = true := by
  decide +kernel

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem center20 : ((out20.drop 93).take 1).all finish20 = true := by
  decide +kernel

set_option maxHeartbeats 950000000 in
set_option maxRecDepth 620000 in
private theorem high20 : (out20.drop 94).all finish20 = true := by
  decide +kernel

private theorem run20all : out20.all finish20 = true := by
  have split : out20 = out20.take 93 ++ (out20.drop 93).take 1 ++ out20.drop 94 := by
    rw [List.append_assoc, show out20.drop 94 = (out20.drop 93).drop 1 from
      (List.drop_drop (i := 1) (j := 93) (l := out20)).symm,
      List.take_append_drop, List.take_append_drop]
  rw [split]
  simp only [List.all_append, low20, center20, high20, Bool.and_self]

set_option maxRecDepth 32768 in
private theorem base27_ok : subprobe base27 = true := by
  unfold subprobe
  rw [memo2_eq]
  change (sums (out20 :: others.tail.map per) 6).all
    (fun v => fastKnown (merge base17 (merge base27 v))) = true
  rw [sums]
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
  have hx := List.all_eq_true.mp run20all u hu
  unfold finish20 at hx
  rw [memo3_eq] at hx
  split at hz
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact List.all_eq_true.mp hx v hv
  · exact (List.not_mem_nil hz).elim

set_option maxRecDepth 32768 in
theorem stageM : ((blockZone27A.drop 203).take 1).all subprobe = true := by
  have mid : (blockZone27A.drop 203).take 1 = [base27] := by decide +kernel
  rw [mid, List.all_cons, base27_ok]
  rfl

end OA09Search
