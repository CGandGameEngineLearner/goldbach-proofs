import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceCenterFinite
import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceTwistAuto
import Conjectures.LanglandsBridges.V2CentralLatticeUntwisting
namespace LiuGlobalTransfer.Form.Automorphic
set_option maxHeartbeats 8000000
variable {A D L : Type} [Group A] [TopologicalSpace A] [CommGroup D] [CommGroup L]
  {rat : A → Prop} {f : A → ℂ}

theorem centerNormalize (h : Automorphic rat f ⊥)
    (d : A →* D) (ld : IsLocallyConstant d) (dr : ∀ a, rat a → d a = 1)
    (z : L →* Subgroup.center A) (hi : Function.Injective (fun l => d (z l).val))
    (K : Set (Subgroup.center A)) (ck : IsCompact K)
    (cover : ∀ a : Subgroup.center A, ∃ b c : Subgroup.center A, ∃ l : L,
      rat b.val ∧ c ∈ K ∧ a = b*c*z l) :
    ∃ χ : D →* ℂˣ, let g := twistLinear (χ.comp d) f
    Automorphic rat g ⊥ ∧ (∃ m : ℕ, 0 < m ∧ ∀ a : A, (∀ b : A, Commute a b) →
      rightReg A (a^m) g = g) := by
  obtain ⟨ω,_,_,_,act⟩ := h.centralCharacter
  let w := (ω.comp z)⁻¹
  let π : Representation ℂ L ℂ := {
    toFun := fun l => (w l).val • LinearMap.id
    map_one' := by simp; rfl
    map_mul' := by intro a b; ext; simp [mul_comm] }
  let δ := d.comp ((Subgroup.center A).subtype.comp z)
  obtain ⟨χ,_,hc,_⟩ := Conjectures.LanglandsBridges.V2CentralLatticeUntwisting
    L D L ℂ π δ (MonoidHom.id L) w hi (fun _ _ => rfl)
  let ψ := χ.comp d
  let g := twistLinear ψ f
  have hg : Automorphic rat g ⊥ := twistAuto ψ (ld.comp χ)
    (fun b hb => by change χ (d b) = 1; rw [dr b hb,map_one]) h
  refine ⟨χ,hg,?_⟩
  rcases hg.centerDichotomy rfl with done|⟨η,lc,rt,eq,inf⟩
  · exact done
  have kill (l : L) : η (z l) = 1 := by
    have ez := act (z l)
    rw [Submodule.mem_bot,sub_eq_zero] at ez
    have val : ψ (z l).val = (ω (z l))⁻¹ := DFunLike.congr_fun hc l
    have fix : rightReg A (z l).val g = g := by
      unfold g
      rw [twistShift,ez,map_smul,smul_smul,val,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
    have ng : g ≠ 0 := by simpa only [Submodule.mem_bot] using hg.2.1
    apply Units.ext
    apply smul_left_injective ℂ ng
    dsimp only
    rw [← eq,fix,Units.val_one,one_smul]
  exfalso
  apply inf
  apply (finiteOnCompact η lc K ck).subset
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,c,l,hb,hc',rfl⟩ := cover a
  exact ⟨c,hc',by rw [map_mul,map_mul,rt b hb,kill,one_mul,mul_one]⟩
#print axioms centerNormalize
end LiuGlobalTransfer.Form.Automorphic
