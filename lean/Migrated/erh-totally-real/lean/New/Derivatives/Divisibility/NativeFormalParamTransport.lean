import New.Derivatives.Divisibility.AuxPrimeUnramifiedCartier

noncomputable section
open New New.Raynaud NumberField MvPowerSeries Finset
open scoped Classical
namespace ERH.AuxPrimeUnramifiedTorus

private def castSeries {p : ℕ} [Fact p.Prime] {R : Type} [Fintype R]
    {W : NativeCMWord R} {u v : MvPowerSeries (W.Mark × Unit) ℂ_[p]}
    (h : u = v) (F : NativeFormalParamInputs p W u) : NativeFormalParamInputs p W v :=
  h ▸ F

private theorem castSeries_t {p : ℕ} [Fact p.Prime] {R : Type} [Fintype R]
    {W : NativeCMWord R} {u v : MvPowerSeries (W.Mark × Unit) ℂ_[p]}
    (h : u = v) (F : NativeFormalParamInputs p W u) (y : W.Mark) :
    (castSeries h F).t y = F.t y := by
  subst v
  rfl

def nativeFormalParamInputs_ofEquiv {p : ℕ} [Fact p.Prime] {R₁ R₂ : Type}
    [Fintype R₁] [Fintype R₂]
    (W₁ : NativeCMWord R₁) (W₂ : NativeCMWord R₂) (e : R₁ ≃ R₂)
    (hg : ∀ r, e (W₁.g r) = W₂.g (e r)) (hc : ∀ r, e (W₁.c r) = W₂.c (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r)
    {u₂ : MvPowerSeries (W₂.Mark × Unit) ℂ_[p]}
    (F : NativeFormalParamInputs p W₁
      (rename ((NativeCMWord.markEquivOfEquiv W₁ W₂ e hmark).symm.prodCongr (Equiv.refl Unit)) u₂)) :
    NativeFormalParamInputs p W₂ u₂ := by
  let eM := NativeCMWord.markEquivOfEquiv W₁ W₂ e hmark
  let eP := eM.prodCongr (Equiv.refl Unit)
  have H := ERH.AuxPrimeUnramified.NativeFormalParamInputs.transportEquiv e hg hc hmark F
  change NativeFormalParamInputs p W₂ (rename eP (rename eP.symm u₂)) at H
  exact castSeries (by simp only [rename_rename, Equiv.self_comp_symm, rename_id, AlgHom.id_apply]) H

theorem nativeFormalParamInputs_ofEquiv_t {p : ℕ} [Fact p.Prime] {R₁ R₂ : Type}
    [Fintype R₁] [Fintype R₂]
    (W₁ : NativeCMWord R₁) (W₂ : NativeCMWord R₂) (e : R₁ ≃ R₂)
    (hg : ∀ r, e (W₁.g r) = W₂.g (e r)) (hc : ∀ r, e (W₁.c r) = W₂.c (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r)
    {u₂ : MvPowerSeries (W₂.Mark × Unit) ℂ_[p]}
    (F : NativeFormalParamInputs p W₁
      (rename ((NativeCMWord.markEquivOfEquiv W₁ W₂ e hmark).symm.prodCongr (Equiv.refl Unit)) u₂)) (y : W₂.Mark) :
    (nativeFormalParamInputs_ofEquiv W₁ W₂ e hg hc hmark F).t y =
      F.t ((NativeCMWord.markEquivOfEquiv W₁ W₂ e hmark).symm y) := by
  change (castSeries _
    (ERH.AuxPrimeUnramified.NativeFormalParamInputs.transportEquiv e hg hc hmark F)).t y = _
  exact castSeries_t _ _ y

end ERH.AuxPrimeUnramifiedTorus
