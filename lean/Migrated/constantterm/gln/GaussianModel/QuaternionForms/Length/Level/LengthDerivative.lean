-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Length.Level.FiniteModules

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule Levels
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels

theorem lev_le_share (l : Z ≤ X) (s : ℝ) : lev s Z Y ≤ .ofReal s * share X Y := by
  obtain p | p := le_or_gt s 0
  · simp [lev_of_nonpos p]
  · exact (ENNReal.div_le_iff' (by simpa) (by simp)).1 (le_iSup₂_of_le Z l (le_iSup₂_of_le s p le_rfl))

theorem share_le {r} (h : ∀ Z ≤ X, Z.FG → ∀ s, 0 < s → lev s Z Y ≤ .ofReal s * r) : share X Y ≤ r :=
  iSup₂_le fun _ l => iSup₂_le fun s p => ENNReal.div_le_of_le_mul' (lev_le_of_fg fun Z k g => h Z (k.trans l) g s p)

theorem le_share {r} (p : 0 < s) (h : .ofReal s * r ≤ lev s X Y) : r ≤ share X Y :=
  (ENNReal.mul_le_mul_iff_right (by simpa) (by simp)).1 (h.trans (lev_le_share le_rfl s))

end Levels

@[gcongr] theorem share_mono (h : X ≤ X') (k : Y' ≤ Y) : share X Y ≤ share X' Y' :=
  share_le fun _ l _ s _ => (lev_anti k).trans (lev_le_share (l.trans h) s)

theorem share_eq_zero (h : Len X Y = 0) : share X Y = 0 := le_zero_iff.1 <| share_le fun _ l _ _ _ => by grw [lev_le_Len, l, h, mul_zero]

theorem share_triangle (X Y Z : Submodule (𝒪 E)ᵐᵒᵖ M) : share X Z ≤ share X Y + share Y Z := share_le fun W l _ s _ => by
  grw [mul_add, ← lev_le_share l, ← lev_le_share (inf_le_left (b := W)), lev, Len.triangle W ((mulϖ s W ⊔ Y) ⊓ W), Len.inf_self]
  refine add_le_add le_rfl ?_
  rw [sup_inf_assoc_of_le _ (mulϖ_le ..), Len.sup_left, Len.eq_zero le_sup_left, zero_add, sup_left_idem, lev]; gcongr; exact inf_le_right

@[simp] theorem share_sup_self : share (X ⊔ Y) Y = share X Y := by
  refine le_antisymm (share_le fun Z l _ s _ => le_of_eq_of_le ?_ (lev_le_share (inf_le_left (b := Z ⊔ Y)) s)) (share_mono le_sup_left le_rfl)
  rw [← lev_sup_self (X := X ⊓ _), sup_comm (X ⊓ _), ← sup_inf_assoc_of_le _ le_sup_right, inf_eq_right.2 (sup_le (sup_comm X Y ▸ l) le_sup_left), lev_sup_self]

theorem share_map_left (X : Submodule (𝒪 E)ᵐᵒᵖ M) (Y) : share (X.map f) Y = share X (Y.comap f) := by
  refine le_antisymm (share_le fun Z l _ s _ => ?_) (share_le fun Z l _ s _ => lev_map f Y ▸ lev_le_share (Submodule.map_mono l) s)
  rw [← inf_eq_right.2 l, map_inf_eq_map_inf_comap, lev_map]; exact lev_le_share inf_le_left s

@[simp] theorem share_self_inf : share X (X ⊓ Y) = share X Y := by
  have h Y : share X Y = share ⊤ (Y.comap X.subtype) := by rw [← share_map_left, map_subtype_top]
  simp [h]

theorem share_map_le : share (X.map f) (Y.map f) ≤ share X Y := by rw [share_map_left]; exact share_mono le_rfl (Submodule.le_comap_map ..)

theorem share_iSup {X : α → Submodule (𝒪 E)ᵐᵒᵖ M} (d : Directed (· ≤ ·) X) : share (⨆ i, X i) Y = ⨆ i, share (X i) Y := by
  cases isEmpty_or_nonempty α
  · simp [iSup_of_empty, share_eq_zero]
  refine le_antisymm (share_le fun Z l g s _ => ?_) (iSup_le fun i => share_mono (le_iSup X i) le_rfl)
  obtain ⟨S, h⟩ := ((fg_iff_compact Z).1 g).exists_finset_of_le_iSup X l
  obtain ⟨i, k⟩ := d.finset_le S
  grw [← le_iSup _ i]; exact lev_le_share (h.trans (iSup₂_le k)) s

theorem Saturated.share_eq (h : Saturated Y) : share X Y = Rk X Y :=
  le_antisymm (share_le fun Z l g s _ => by grw [lev, h.Len_level g, l])
    (Rk.le_of_fg fun Z l g => by simpa [lev, h.Len_level g] using lev_le_share (Y := Y) l 1)

theorem Levels.share_top_le [IsLat (𝒪 E) M] : share X Y ≤ Rk (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M) ⊥ := (share_mono le_top bot_le).trans_eq saturated_bot.share_eq
theorem share_ne_top (g : X.FG) : share X Y ≠ ∞ := by
  obtain ⟨n, f, rfl⟩ := exists_onto g
  rw [share_map_left]; exact ne_top_of_le_ne_top (by simp) share_top_le

@[simp, aesop (rule_sets := [finiteness]) safe apply] theorem share_ne_top' [Module.Finite (𝒪 E)ᵐᵒᵖ (M ⧸ Y)] : share X Y ≠ ∞ := by
  have := share_map_left Y.mkQ X ⊥
  rw [Submodule.comap_bot, ker_mkQ] at this
  exact this ▸ ne_top_of_le_ne_top (share_ne_top Module.Finite.fg_top) (share_mono le_top le_rfl)

namespace Levels

theorem Len_twice (p : 0 ≤ s) (q : 0 ≤ t) : Len Z (mulϖ t (mulϖ s X) ⊔ Y) = Len Z (mulϖ (s + t) X ⊔ Y) := by
  rw [add_comm]
  refine le_antisymm ?_ (by grw [mulϖ_mulϖ_le])
  grw [Len.triangle Z (mulϖ (t + s) X ⊔ Y) (mulϖ t _ ⊔ Y), Len.sup_sup, Len_mulϖ_mulϖ q p]; simp

theorem lev_add (p : 0 ≤ s) (q : 0 ≤ t) : lev (s + t) X Y = lev t (mulϖ s X) Y + lev s X Y := by
  have := Len.sup_left (mulϖ s X) X (mulϖ (s + t) X ⊔ Y)
  rw [sup_eq_right.2 (mulϖ_le s X), ← sup_assoc, sup_of_le_left (a := mulϖ s X) (mulϖ_mono (le_add_of_nonneg_right (a := s) q) (le_refl X))] at this
  rwa [lev, lev, Len_twice p q]

theorem lev_le_mulϖ (g : X.FG) (l : Z ≤ mulϖ s X) : lev t Z Y ≤ lev t (mulϖ s X) Y := lev_le_of_fg fun W k h => by
  replace k := k.trans l
  rw [← mulϖ_max] at k ⊢
  have p := le_max_right s 0
  generalize max s 0 = s at *
  have := (tendsto_Len_near g (l := 𝓝[>] s) tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).const_add (lev t (mulϖ s X) Y)
  refine ge_of_tendsto (by simpa using this) (eventually_nhdsWithin_of_forall (s := Set.Ioi s) (a := s) fun u l => ?_)
  obtain ⟨V, g, a, b⟩ := exists_fg_between (exists_near E p l).choose_spec g
  refine (Len_level_mono (g.sup h) (le_sup_of_le_left le_sup_right) t).trans ((Len.mono_left (sup_le b k)).trans ?_)
  refine (Len.triangle _ (mulϖ t (mulϖ s X) ⊔ Y) _).trans (add_le_add le_rfl ?_)
  grw [Len.sup_sup, Len_mulϖ_le, Len.self, add_zero]; exact Len.anti_right (le_sup_of_le_left a)

end Levels

theorem Saturated.share_mulϖ_eq (h : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ M)) (s : ℝ) : share (mulϖ s X) (mulϖ s Y) = share X Y := by
  obtain p | p := le_total s 0
  · simp [mulϖ_of_nonpos p]
  have e {Z t} (q : 0 < t) : lev t (mulϖ s Z) (mulϖ s Y) = lev t Z Y := by
    rw [lev, lev, Len_twice p q.le, add_comm, ← Len_twice q.le p, ← mulϖ_sup, h.Len_mulϖ_eq]
  refine le_antisymm (share_le fun W l g t q => ?_) (share_le fun Z l _ t q => e q ▸ lev_le_share (mulϖ_mono le_rfl l) t)
  obtain ⟨Z, l, g, k⟩ := exists_fg_le_mulϖ g l
  grw [lev_le_mulϖ g k, e q, lev_le_share l]

theorem share_mulϖ_img (p : 0 ≤ s) (a : 𝒪 E) : share (mulϖ s ⊤) (img a) = .ofReal (1 - rks s (a : E)) := by
  have e {t} (q : 0 < t) : lev t (mulϖ s ⊤) (img a) = .ofReal (lenTo (s + t) (a : E) - lenTo s (a : E)) := by
    rw [ENNReal.ofReal_sub _ (lenTo_nonneg ..), ← lev_img, lev_add p q.le, lev_img, ENNReal.add_sub_cancel_right (by simp)]
  refine le_antisymm (share_le fun Z l _ t q => ?_) (le_of_tendsto (x := 𝓝[>] s)
    (ENNReal.tendsto_ofReal (((tendsto_rks_right s (a : E)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).const_sub 1)) ?_)
  · grw [lev_le_mulϖ Module.Finite.fg_top l, e q, lenTo_sub_le p (by linarith), add_sub_cancel_left, ENNReal.ofReal_mul q.le]
  · filter_upwards [self_mem_nhdsWithin] with t l
    have q : 0 < t - s := sub_pos.2 l
    exact le_share q (by grw [e q, ← ENNReal.ofReal_mul q.le, add_sub_cancel, le_lenTo_sub p (le_of_lt l)])

@[simp] theorem share_top_img (a : 𝒪 E) : share ⊤ (img a) = .ofReal (1 - rks 0 (a : E)) := by simpa using share_mulϖ_img le_rfl a

end QuaternionForms
