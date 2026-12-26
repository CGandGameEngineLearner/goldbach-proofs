import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.IndexCheck
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RollTwo
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Memo0
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Memo1
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Memo2

open OA09Flags
namespace OA09Search

def note1 := memo1A
def note2 := memo2A
def note3 := memo3A
def note4 := memo4A ++ memo4B ++ memo4C ++ memo4D

def layer1 := [out27] ++ layer2
def calc1 := extend [out27] memo2Key

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
private theorem roll10 : calc1 0 = note1 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
private theorem roll11 : calc1 1 = note1 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
private theorem roll12 : calc1 2 = note2 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
private theorem roll13 : calc1 3 = note3 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 260000 in
private theorem roll14 : calc1 4 = note4 := by
  decide +kernel

def memo1Key := record calc1 note1 note2 note3 note4

lemma memo1_eq : memo1Key = sums layer1 := by
  unfold memo1Key
  rw [record_ok roll10 roll11 roll12 roll13 roll14]
  rw [calc1, memo2_eq, extend_eq]; rfl

def compactProbe (u : Out) : Bool :=
  (memo1Key (6-u.1)).all (fun v => fastKnown (merge u v))

lemma compactAll {l : List Out} (h : l.all compactProbe = true) : l.all probe = true := by
  rw [probe_eq]
  apply List.all_eq_true.mpr
  intro u hu
  have hit := List.all_eq_true.mp h u hu
  unfold compactProbe at hit
  rw [memo1_eq] at hit
  apply List.all_eq_true.mpr
  intro v hv
  exact fastKnown_ok (List.all_eq_true.mp hit v hv)

end OA09Search
