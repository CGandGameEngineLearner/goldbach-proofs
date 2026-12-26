import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Select
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Group0
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Group1
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Group2
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Zone04
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Table17
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Zone20
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Table27

open OA09Flags
namespace OA09Search

open OA09Fix
def per (p : ℕ) := ([out0,out1,out2,out3,out4,out5,out6,out7,out8,out9,out10,out11,out12,out13,out14,out15,out16,out17,out18,out19,out20,out21,out22,out23,out24,out25,out26,out27] : List (List Out)).getD p []
def tailOwners : List ℕ := [27,20,4,7,5,12,25,2,13,8,10,18,22,23,24,0,1,3,6,9,11,14,15,16,19,21,26]
def owners : List ℕ := 17 :: tailOwners

lemma owners_ok : owners.Nodup ∧ owners.toFinset = P := by
  decide +kernel


def cached (rest : List (List Out)) : ℕ → List Out
  | 0 => sums rest 0
  | 1 => sums rest 1
  | 2 => sums rest 2
  | 3 => sums rest 3
  | 4 => sums rest 4
  | 5 => sums rest 5
  | 6 => sums rest 6
  | n => sums rest n

def probe (u : Out) : Bool :=
  (cached (tailOwners.map per) (6-u.1)).all (fun v => known (merge u v))

theorem probe_eq : probe = inspect (tailOwners.map per) := by
  funext u
  have h : ∀ n, cached (tailOwners.map per) n = sums (tailOwners.map per) n := by
    intro n
    unfold cached
    split <;> rfl
  unfold probe inspect
  rw [h]

end OA09Search
