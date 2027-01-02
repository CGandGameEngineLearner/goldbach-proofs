-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Assembly.TensorProduct.FromEtaleCohomology
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
namespace AutomorphicTensorProduct
theorem etCoh : EtCoh := fun l _ => ⟨EtaleCohomologyTheory.W l, EtaleCohomologyTheory.weilCoh l, EtaleCohomologyTheory.etIn l⟩
theorem selberg_and_ramanujan_maass : (MaassForm.Selberg ∧ MaassForm.Ramanujan) ∧ MaassForm.SelbergMod ∧ MaassForm.RamanujanMod := fromEt etCoh
theorem tensor : T1 := t1FromEt etCoh
theorem coreAll : Core := coreFromCoh (hasCoh etCoh)
end AutomorphicTensorProduct
