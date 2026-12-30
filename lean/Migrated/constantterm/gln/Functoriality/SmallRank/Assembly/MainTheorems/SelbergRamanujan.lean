-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Statements.MaassForms.ModerateGrowth
import Functoriality.SmallRank.Assembly.TensorProduct.Main
namespace Maass
theorem selberg : MaassForm.Selberg := AutomorphicTensorProduct.selberg_and_ramanujan_maass.1.1
theorem ramanujan : MaassForm.Ramanujan := AutomorphicTensorProduct.selberg_and_ramanujan_maass.1.2
theorem selbergMod : MaassForm.SelbergMod := AutomorphicTensorProduct.selberg_and_ramanujan_maass.2.1
theorem ramanujanMod : MaassForm.RamanujanMod := AutomorphicTensorProduct.selberg_and_ramanujan_maass.2.2
theorem final : (MaassForm.Selberg ∧ MaassForm.Ramanujan) ∧ MaassForm.SelbergMod ∧ MaassForm.RamanujanMod :=
  ⟨⟨selberg, ramanujan⟩, selbergMod, ramanujanMod⟩
end Maass
