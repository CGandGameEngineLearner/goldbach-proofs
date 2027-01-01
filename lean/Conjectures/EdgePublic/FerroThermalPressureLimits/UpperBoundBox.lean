import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.OpenBoxDyadic
import Conjectures.EdgePublic.FerroThermalPressureLimits.NeumannCoarse
import Conjectures.EdgePublic.FerroThermalPressureLimits.BoxCollision
import Conjectures.EdgePublic.FerroThermalPressureLimits.BoxPoincare

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part 6c: Single-Box Neumann Upper Bound via Coarse Averaging & 1-to-1 Sublevel Weyl Comparison -/

/-- Helper: two `Fin p → α` with the same multiset differ by a permutation of `Fin p`. -/
private lemma exists_perm_of_multiset_eq {α : Type*} {p : ℕ} {q₁ q₂ : Fin p → α}
    (h : Multiset.ofList (List.ofFn q₁) = Multiset.ofList (List.ofFn q₂)) :
    ∃ σ : Equiv.Perm (Fin p), q₁ = q₂ ∘ σ := by
  induction p with
  | zero => exact ⟨Equiv.refl _, funext fun i => Fin.elim0 i⟩
  | succ p ih =>
    have hmem : q₁ 0 ∈ List.ofFn q₂ := by
      have h1 : q₁ 0 ∈ Multiset.ofList (List.ofFn q₁) := by
        change q₁ 0 ∈ List.ofFn q₁; exact List.mem_ofFn.mpr ⟨0, rfl⟩
      rwa [h] at h1
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    let τ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 j
    let q₂' : Fin (p + 1) → α := q₂ ∘ τ
    have h0 : q₂' 0 = q₁ 0 := by simp [q₂', τ, hj]
    have hperm_τ : Multiset.ofList (List.ofFn q₂') = Multiset.ofList (List.ofFn q₂) := by
      have hm_τ : Multiset.map τ (Finset.univ : Finset (Fin (p + 1))).val = Finset.univ.val := by
        have := congr_arg Finset.val (show (Finset.univ : Finset (Fin (p + 1))).map τ.toEmbedding = Finset.univ by
          ext k; simp)
        simp
      have hof : ∀ f : Fin (p + 1) → α, Multiset.ofList (List.ofFn f) = Multiset.map f Finset.univ.val := fun f => by
        change Multiset.ofList (List.ofFn f) = Multiset.map f (Multiset.ofList (List.finRange (p + 1)))
        rw [Multiset.map_coe, List.ofFn_eq_map]
      rw [hof q₂', hof q₂, show q₂' = q₂ ∘ τ from rfl, ← Multiset.map_map, hm_τ]
    have hcons : Multiset.ofList (List.ofFn q₁) = q₁ 0 ::ₘ Multiset.ofList (List.ofFn (q₁ ∘ Fin.succ)) := by
      rw [List.ofFn_succ]; rfl
    have hcons' : Multiset.ofList (List.ofFn q₂') = q₁ 0 ::ₘ Multiset.ofList (List.ofFn (q₂' ∘ Fin.succ)) := by
      rw [← h0, List.ofFn_succ]; rfl
    have htail : Multiset.ofList (List.ofFn (q₁ ∘ Fin.succ)) = Multiset.ofList (List.ofFn (q₂' ∘ Fin.succ)) :=
      (Multiset.cons_inj_right (q₁ 0)).mp (hcons.symm.trans (h.trans (hperm_τ.symm.trans hcons')))
    obtain ⟨σ', hσ'⟩ := ih htail
    let σLift : Equiv.Perm (Fin (p + 1)) :=
      { toFun := Fin.cases 0 (fun k => (σ' k).succ)
        invFun := Fin.cases 0 (fun k => (σ'.symm k).succ)
        left_inv := fun k => Fin.cases (by simp) (fun i => by simp) k
        right_inv := fun k => Fin.cases (by simp) (fun i => by simp) k }
    refine ⟨σLift.trans τ, funext fun k => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [σLift, τ, hj]
    · have := congr_fun hσ' i; simpa [σLift, q₂', Function.comp] using this

/-- Sublevel cardinality comparison implies Boltzmann exponential sum domination. -/
lemma exp_sum_le_of_sublevel_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (a : α → ℝ) (b : β → ℝ) {t C : ℝ} (ht : 0 < t) (hC : 0 < C)
    (hcard : ∀ i ∈ S, (S.filter fun i' => a i' ≤ a i).card ≤ (T.filter fun j => b j ≤ C * a i).card) :
    ∑ i ∈ S, Real.exp (-t * a i) ≤ ∑ j ∈ T, Real.exp (-(t / C) * b j) := by
  have haux : ∀ (n : ℕ) (S : Finset α) (T : Finset β), S.card = n →
      (∀ i ∈ S, (S.filter fun i' => a i' ≤ a i).card ≤ (T.filter fun j => b j ≤ C * a i).card) →
      ∑ i ∈ S, Real.exp (-t * a i) ≤ ∑ j ∈ T, Real.exp (-(t / C) * b j) := by
    intro n; induction n with
    | zero =>
      intro S T hS _; rw [Finset.card_eq_zero.mp hS, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    | succ n ih =>
      intro S T hS hc
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀S, hi₀max⟩ := S.exists_max_image a hSne
      let T₀ := T.filter fun j => b j ≤ C * a i₀
      have hS_eq : S.filter (fun i' => a i' ≤ a i₀) = S :=
        Finset.filter_eq_self.mpr fun i hi => hi₀max i hi
      have hT₀_ge : n + 1 ≤ T₀.card := by have := hc i₀ hi₀S; rw [hS_eq, hS] at this; exact this
      have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀T₀, hj₀max⟩ := T₀.exists_max_image b hT₀_ne
      have hj₀T : j₀ ∈ T := (Finset.mem_filter.mp hj₀T₀).1
      have hbj₀ : b j₀ ≤ C * a i₀ := (Finset.mem_filter.mp hj₀T₀).2
      have hpt : Real.exp (-t * a i₀) ≤ Real.exp (-(t / C) * b j₀) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (t / C) * b j₀ ≤ (t / C) * (C * a i₀) :=
          mul_le_mul_of_nonneg_left hbj₀ (div_nonneg ht.le hC.le)
        have h2 : (t / C) * (C * a i₀) = t * a i₀ := by field_simp [hC.ne']
        linarith
      have hih := ih (S.erase i₀) (T.erase j₀) (by rw [Finset.card_erase_of_mem hi₀S, hS]; omega)
        (fun i hi => by
          have hiS : i ∈ S := Finset.mem_of_mem_erase hi
          by_cases hbj : b j₀ ≤ C * a i
          · have hsub : T₀.erase j₀ ⊆ (T.erase j₀).filter fun j => b j ≤ C * a i := fun j hj =>
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1⟩,
                (hj₀max j (Finset.mem_of_mem_erase hj)).trans hbj⟩
            calc ((S.erase i₀).filter fun i' => a i' ≤ a i).card
                ≤ (S.erase i₀).card := Finset.card_filter_le _ _
              _ = n := by rw [Finset.card_erase_of_mem hi₀S, hS]; omega
              _ ≤ T₀.card - 1 := by omega
              _ = (T₀.erase j₀).card := (Finset.card_erase_of_mem hj₀T₀).symm
              _ ≤ _ := Finset.card_le_card hsub
          · have heq : (T.erase j₀).filter (fun j => b j ≤ C * a i) = T.filter (fun j => b j ≤ C * a i) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun he => hbj (he ▸ h2), h1⟩, h2⟩⟩
            rw [heq]
            exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset i₀ S))).trans (hc i hiS))
      rw [← Finset.add_sum_erase S _ hi₀S, ← Finset.add_sum_erase T _ hj₀T]
      exact add_le_add hpt hih
  exact haux S.card S T rfl hcard

/-- Exact sublevel dimension bound on `symSub G p`. -/
lemma sym_neumann_count_le {G : Fin 3 → ℕ} (hG : ∀ i, 0 < G i) (p : ℕ) (E : ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin p → GridPt G)))
    (hW_sym : W ≤ symSub G p)
    (hW_en : ∀ g ∈ W, gridEnergyP G g.ofLp ≤ E * ‖g‖ ^ 2) :
    Module.finrank ℝ W ≤
      ((Finset.univ : Finset (Sym (GridPt G) p)).filter fun m => (m.1.map (neumEig3D G)).sum ≤ E).card := by
  have ho : Orthonormal ℝ (fun qs : Fin p → GridPt G => WithLp.toLp 2 (neumModeP G qs)) := by
    rw [orthonormal_iff_ite]; intro q₁ q₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
    rw [show ∑ x : Fin p → GridPt G, neumModeP G q₂ x * neumModeP G q₁ x =
        ∑ x : Fin p → GridPt G, neumModeP G q₁ x * neumModeP G q₂ x from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    exact neumModeP_orthonormal hG q₁ q₂
  let b : OrthonormalBasis (Fin p → GridPt G) ℝ (EuclideanSpace ℝ (Fin p → GridPt G)) :=
    OrthonormalBasis.mk ho (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card ho.linearIndependent, finrank_euclideanSpace])).ge
  have hE_expand : ∀ g : EuclideanSpace ℝ (Fin p → GridPt G),
      gridEnergyP G g.ofLp = ∑ qs : Fin p → GridPt G, (∑ k : Fin p, neumEig3D G (qs k)) * (inner ℝ (b qs) g) ^ 2 := by
    intro g
    have hg_exp : ∀ c, g.ofLp c = ∑ qs : Fin p → GridPt G, inner ℝ (b qs) g * neumModeP G qs c := fun c => by
      have h := congr_fun (congr_arg WithLp.ofLp (b.sum_repr' g).symm) c
      simpa [b, OrthonormalBasis.coe_mk] using h
    have hstep : ∀ (k : Fin p) (d : Fin 3) (c : Fin p → GridPt G),
        (g.ofLp (Function.update c k (Function.update (c k) d (finNext (c k d)))) - g.ofLp c) ^ 2 =
        ∑ q₁, ∑ q₂, inner ℝ (b q₁) g * inner ℝ (b q₂) g *
          ((neumModeP G q₁ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₁ c) *
           (neumModeP G q₂ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₂ c)) := fun k d c => by
      rw [hg_exp, hg_exp, ← Finset.sum_sub_distrib, sq]
      simp_rw [← mul_sub, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [gridEnergyP]
    simp_rw [hstep]
    have hswap : ∀ (f : Fin p → Fin 3 → (Fin p → GridPt G) → (Fin p → GridPt G) → (Fin p → GridPt G) → ℝ),
        ∑ k, ∑ d, ∑ c, ∑ q₁, ∑ q₂, f k d c q₁ q₂ = ∑ q₁, ∑ q₂, ∑ k, ∑ d, ∑ c, f k d c q₁ q₂ := fun f => by
      calc ∑ k, ∑ d, ∑ c, ∑ q₁, ∑ q₂, f k d c q₁ q₂
          = ∑ k, ∑ d, ∑ q₁, ∑ q₂, ∑ c, f k d c q₁ q₂ :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
        _ = ∑ k, ∑ q₁, ∑ q₂, ∑ d, ∑ c, f k d c q₁ q₂ :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
        _ = ∑ q₁, ∑ q₂, ∑ k, ∑ d, ∑ c, f k d c q₁ q₂ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
    have hrow : ∀ q₂, (1 / 2 : ℝ) * ∑ k, ∑ d, ∑ c,
          inner ℝ (b q₁) g * inner ℝ (b q₂) g *
            ((neumModeP G q₁ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₁ c) *
             (neumModeP G q₂ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₂ c)) =
        inner ℝ (b q₁) g * inner ℝ (b q₂) g * (if q₁ = q₂ then ∑ k, neumEig3D G (q₁ k) else 0) := fun q₂ => by
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, neumModeP_energy_pair hG q₁ q₂]
    simp_rw [hrow]
    rw [Finset.sum_eq_single q₁]
    · simp [sq]; ring
    · intro q₂ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ q₁) h
  let eigM : Sym (GridPt G) p → ℝ := fun m => (m.1.map (neumEig3D G)).sum
  let lowM : Finset (Sym (GridPt G) p) := Finset.univ.filter fun m => eigM m ≤ E
  let orbit : Sym (GridPt G) p → Finset (Fin p → GridPt G) := fun m =>
    Finset.univ.filter fun qs => Multiset.ofList (List.ofFn qs) = m.1
  have horb_ne : ∀ m : Sym (GridPt G) p, (orbit m).Nonempty := fun ⟨ms, hms⟩ => by
    rcases Quot.exists_rep ms with ⟨L, rfl⟩
    have hlen : L.length = p := by simpa using hms
    refine ⟨fun k => L.get (k.cast hlen.symm), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    congr 1; apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
  have horb_eig : ∀ (m : Sym (GridPt G) p) (qs : Fin p → GridPt G), qs ∈ orbit m →
      ∑ k : Fin p, neumEig3D G (qs k) = eigM m := fun m qs hqs => by
    dsimp only [eigM]; rw [← (Finset.mem_filter.mp hqs).2, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  let symVec : Sym (GridPt G) p → EuclideanSpace ℝ (Fin p → GridPt G) := fun m =>
    (Real.sqrt ((orbit m).card : ℝ))⁻¹ • ∑ qs ∈ orbit m, b qs
  let proj : W →ₗ[ℝ] (lowM → ℝ) :=
    { toFun := fun g m => inner ℝ (symVec m.1) g.1
      map_add' := fun _ _ => funext fun _ => inner_add_right _ _ _
      map_smul' := fun _ _ => funext fun _ => by simp [inner_smul_right] }
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨g, hg⟩ hker
    have hcoeff_zero : ∀ m ∈ lowM, ∀ qs ∈ orbit m, inner ℝ (b qs) g = 0 := by
      intro m hm qs hqs
      have h0 : inner ℝ (symVec m) g = 0 := congr_fun hker ⟨m, hm⟩
      dsimp only [symVec] at h0; rw [real_inner_smul_left, sum_inner] at h0
      have hpos_c : 0 < ((orbit m).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos (horb_ne m))
      have hsum0 : ∑ q' ∈ orbit m, inner ℝ (b q') g = 0 :=
        (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hpos_c).ne')
      have hconst : ∀ q' ∈ orbit m, inner ℝ (b q') g = inner ℝ (b qs) g := fun q' hq' => by
        obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq ((Finset.mem_filter.mp hq').2.trans (Finset.mem_filter.mp hqs).2.symm)
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, b, OrthonormalBasis.coe_mk]
        let φ : (Fin p → GridPt G) ≃ (Fin p → GridPt G) :=
          { toFun := fun c => c ∘ σ.symm
            invFun := fun c => c ∘ σ
            left_inv := fun c => funext fun k => by simp
            right_inv := fun c => funext fun k => by simp }
        refine Fintype.sum_equiv φ _ _ fun c => ?_
        have hmode : neumModeP G q' c = neumModeP G qs (φ c) := by
          rw [hσ]; dsimp only [neumModeP, φ, Function.comp]
          have heq := Equiv.prod_comp σ fun k => neumMode3D G (qs k) (c (σ.symm k))
          exact (Finset.prod_congr rfl fun k _ => by simp).trans heq
        rw [hmode, show g.ofLp c = g.ofLp (φ c) by simpa [φ] using (hW_sym hg σ.symm c).symm]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left hpos_c.ne'
    apply Subtype.ext; by_contra hne
    have hnorm_eq : ‖g‖ ^ 2 = ∑ qs : Fin p → GridPt G, (inner ℝ (b qs) g) ^ 2 := by
      simpa [real_inner_self_eq_norm_sq] using (b.sum_sq_inner_right g).symm
    have hex : ∃ qs : Fin p → GridPt G, inner ℝ (b qs) g ≠ 0 := by
      by_contra hall; push Not at hall
      have : ‖g‖ ^ 2 = 0 := by rw [hnorm_eq]; simp [hall]
      exact hne (norm_eq_zero.mp (by nlinarith [norm_nonneg g]))
    rcases hex with ⟨qs₀, hqs₀⟩
    have hlt_E : E * ‖g‖ ^ 2 < gridEnergyP G g.ofLp := by
      rw [hE_expand g, hnorm_eq, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun qs _ => ?_) ⟨qs₀, Finset.mem_univ _, ?_⟩
      · by_cases hc : inner ℝ (b qs) g = 0
        · simp [hc]
        · let m : Sym (GridPt G) p := ⟨Multiset.ofList (List.ofFn qs), by simp⟩
          have hm_mem : qs ∈ orbit m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hgt : E < ∑ k : Fin p, neumEig3D G (qs k) := by
            rw [horb_eig m qs hm_mem]
            exact lt_of_not_ge fun hle => hc (hcoeff_zero m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩) qs hm_mem)
          exact mul_le_mul_of_nonneg_right hgt.le (sq_nonneg _)
      · let m₀ : Sym (GridPt G) p := ⟨Multiset.ofList (List.ofFn qs₀), by simp⟩
        have hm₀ : qs₀ ∈ orbit m₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hgt : E < ∑ k : Fin p, neumEig3D G (qs₀ k) := by
          rw [horb_eig m₀ qs₀ hm₀]
          exact lt_of_not_ge fun hle => hqs₀ (hcoeff_zero m₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩) qs₀ hm₀)
        exact mul_lt_mul_of_pos_right hgt (by positivity : 0 < (inner ℝ (b qs₀) g) ^ 2)
    linarith [hW_en g hg, hlt_E]
  calc Module.finrank ℝ W ≤ Module.finrank ℝ (lowM → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = lowM.card := by simp [Module.finrank_fintype_fun_eq_card]

/-- Equivalence between `Box3 (fun i => b_hi i - a i)` and `boxSet l a b_hi`. -/
def boxEquiv {l : ℕ} {a b_hi : Fin 3 → ℕ} (hhi : ∀ i, b_hi i ≤ l + 3) :
    Box3 (fun i => b_hi i - a i) ≃ boxSet l a b_hi where
  toFun u :=
    have : NeZero (l + 3) := ⟨by have := hhi 0; have := (u 0).isLt; omega⟩
    ⟨fun i => ((a i + (u i).val : ℕ) : ZMod (l + 3)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      have hlt : a i + (u i).val < b_hi i := by have := (u i).isLt; dsimp only at *; omega
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hlt (hhi i))]; exact ⟨by omega, hlt⟩⟩⟩
  invFun x i :=
    ⟨(x.1 i).val - a i, by have hx := (Finset.mem_filter.mp x.2).2 i; dsimp only at *; omega⟩
  left_inv u := funext fun i => Fin.ext (by
    have : NeZero (l + 3) := ⟨by have := hhi 0; have := (u 0).isLt; dsimp only at *; omega⟩
    have hlt : a i + (u i).val < b_hi i := by have := (u i).isLt; dsimp only at *; omega
    dsimp only; rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hlt (hhi i))]; omega)
  right_inv x := Subtype.ext (funext fun i => by
    have : NeZero (l + 3) := ⟨by have := hhi 0; have := (Finset.mem_filter.mp x.2).2 0; omega⟩
    have hx := (Finset.mem_filter.mp x.2).2 i
    dsimp only; rw [show a i + ((x.1 i).val - a i) = (x.1 i).val by omega, ZMod.natCast_zmod_val])

private lemma boxEquiv_val {l : ℕ} {a b_hi : Fin 3 → ℕ} (hhi : ∀ i, b_hi i ≤ l + 3)
    (u : Box3 (fun i => b_hi i - a i)) (i : Fin 3) :
    ((boxEquiv hhi u).1 i).val = a i + (u i).val := by
  have : NeZero (l + 3) := ⟨by have := hhi 0; have := (u 0).isLt; dsimp only at *; omega⟩
  have hlt : a i + (u i).val < b_hi i := by have := (u i).isLt; dsimp only at *; omega
  change (((a i + (u i).val : ℕ) : ZMod (l + 3)).val) = a i + (u i).val
  exact ZMod.val_natCast_of_lt (lt_of_lt_of_le hlt (hhi i))

/-- Particle representation `f : (Fin p → Box3 L) → ℝ` of a state `v : B → Bool`. -/
noncomputable def stateToParticle {l p : ℕ} {a b_hi : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3) (v : (boxSet l a b_hi → Bool) → ℝ) :
    (Fin p → Box3 (fun i => b_hi i - a i)) → ℝ := fun x =>
  if Function.Injective x then
    v (fun y => !decide (y ∈ Finset.univ.image fun k : Fin p => boxEquiv hhi (x k)))
  else 0

lemma stateToParticle_perm {l p : ℕ} {a b_hi : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3) (v : (boxSet l a b_hi → Bool) → ℝ)
    (σ : Equiv.Perm (Fin p)) (x : Fin p → Box3 (fun i => b_hi i - a i)) :
    stateToParticle hhi v (x ∘ σ) = stateToParticle hhi v x := by
  dsimp only [stateToParticle]
  have hinj : Function.Injective (x ∘ σ) ↔ Function.Injective x :=
    ⟨fun h a b hab => by
      have := h (show x (σ (σ.symm a)) = x (σ (σ.symm b)) by simpa using hab)
      exact σ.symm.injective this, fun h => h.comp σ.injective⟩
  have himg : (Finset.univ.image fun k : Fin p => boxEquiv hhi (x (σ k))) =
      Finset.univ.image fun k : Fin p => boxEquiv hhi (x k) := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => ⟨σ k, hk⟩, fun ⟨k, hk⟩ => ⟨σ.symm k, by simpa using hk⟩⟩
  by_cases hx : Function.Injective x
  · rw [ite_eq_left (hinj.mpr hx), ite_eq_left hx]
    change v (fun y => !decide (y ∈ Finset.univ.image fun k : Fin p => boxEquiv hhi (x (σ k)))) = _
    rw [himg]
  · rw [ite_eq_right (fun h => hx (hinj.mp h)), ite_eq_right hx]

/-- Exact fiber cardinality: number of injective enumerations of a `p`-element finset is `p!`. -/
private lemma card_inj_enum {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (S : Finset α) (hS : S.card = p) :
    ((Finset.univ : Finset (Fin p → α)).filter fun x => Function.Injective x ∧ Finset.univ.image x = S).card =
      p.factorial := by
  let e0 : Fin p ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let emb : Equiv.Perm (Fin p) → (Fin p → α) := fun σ k => (e0 (σ k)).1
  have hbij : (Finset.univ : Finset (Equiv.Perm (Fin p))).image emb =
      Finset.univ.filter fun x => Function.Injective x ∧ Finset.univ.image x = S := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨fun k₁ k₂ h => σ.injective (e0.injective (Subtype.ext h)), ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, emb]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ (e0 (σ k)).2, fun hy => ⟨σ.symm (e0.symm ⟨y, hy⟩), by simp⟩⟩
    · rintro ⟨hinj, himg⟩
      have hmem : ∀ k : Fin p, x k ∈ S := fun k => himg ▸ Finset.mem_image_of_mem x (Finset.mem_univ k)
      let f : Fin p → Fin p := fun k => e0.symm ⟨x k, hmem k⟩
      have hf_inj : Function.Injective f := fun k₁ k₂ h =>
        hinj (congr_arg Subtype.val (e0.symm.injective h))
      refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), funext fun k => by simp [emb, f]⟩
  rw [← hbij, Finset.card_image_of_injective _ fun σ₁ σ₂ h => by
    ext k; exact congr_arg Fin.val (e0.injective (Subtype.ext (congr_fun h k))),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Exact norm and energy transfer from `secSub B p` to `stateToParticle`. -/
lemma stateToParticle_norm_energy {l p : ℕ} {a b_hi : Fin 3 → ℕ}
    (hhi : ∀ i, b_hi i ≤ l + 3)
    (E_B : Finset (boxSet l a b_hi × boxSet l a b_hi))
    (hE_eq : E_B = (boxEdges l a b_hi).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩))
    (v : EuclideanSpace ℝ (boxSet l a b_hi → Bool)) (hv : v ∈ secSub (boxSet l a b_hi) p) :
    let f := stateToParticle (p := p) hhi v.ofLp
    (∑ x : Fin p → Box3 (fun i => b_hi i - a i), if Function.Injective x then f x ^ 2 else 0) =
      (p.factorial : ℝ) * ‖v‖ ^ 2 ∧
    rawEnergyP f = 2 * (p.factorial : ℝ) * dotProduct v.ofLp ((graphHB (boxSet l a b_hi) E_B).mulVec v.ofLp) := by
  intro f
  let B := boxSet l a b_hi
  let L : Fin 3 → ℕ := fun i => b_hi i - a i
  let eB := boxEquiv (l := l) (a := a) hhi
  let cfgOf (x : Fin p → Box3 L) : B → Bool := fun y => !decide (y ∈ Finset.univ.image fun k => eB (x k))
  have hcfg_dc : ∀ x : Fin p → Box3 L, Function.Injective x → downCount B (cfgOf x) = p := fun x hx => by
    unfold downCount
    have : (Finset.univ.filter fun y : B => cfgOf x y = false) = Finset.univ.image (fun k => eB (x k)) := by
      ext y; simp [cfgOf]
    rw [this, Finset.card_image_of_injective _ (show Function.Injective (fun k => eB (x k)) from eB.injective.comp hx),
        Finset.card_univ, Fintype.card_fin]
  have hnorm_eq : (∑ x : Fin p → Box3 L, if Function.Injective x then f x ^ 2 else 0) =
      (p.factorial : ℝ) * ‖v‖ ^ 2 := by
    rw [← Finset.sum_filter,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x : Fin p → Box3 L => Function.Injective x)
        (t := Finset.univ.filter fun η : B → Bool => downCount B η = p)
        (g := cfgOf) (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcfg_dc x (Finset.mem_filter.mp hx).2⟩)]
    have hfib : ∀ η ∈ Finset.univ.filter (fun η : B → Bool => downCount B η = p),
        ∑ x ∈ (Finset.univ.filter fun x : Fin p → Box3 L => Function.Injective x).filter (fun x => cfgOf x = η),
          f x ^ 2 = (p.factorial : ℝ) * (v.ofLp η) ^ 2 := fun η hη => by
      have hdc : (Finset.univ.filter fun y : B => η y = false).card = p := (Finset.mem_filter.mp hη).2
      let S := (Finset.univ.filter fun y : B => η y = false).image eB.symm
      have hSc : S.card = p := by rw [Finset.card_image_of_injective _ eB.symm.injective, hdc]
      have hset : ((Finset.univ.filter fun x : Fin p → Box3 L => Function.Injective x).filter fun x => cfgOf x = η) =
          Finset.univ.filter fun x => Function.Injective x ∧ Finset.univ.image x = S := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, hce⟩; refine ⟨hx, ?_⟩; ext u; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩
            refine ⟨eB (x k), ?_, by simp⟩
            rw [← hce]; simp [cfgOf]
          · rintro ⟨y, hy, rfl⟩
            have hf : cfgOf x y = false := by rw [hce, hy]
            simp only [cfgOf, Bool.not_eq_false', decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and] at hf
            rcases hf with ⟨k, hk⟩; exact ⟨k, by rw [← hk]; simp⟩
        · rintro ⟨hx, himg⟩; refine ⟨hx, funext fun y => ?_⟩
          have hmem : y ∈ (Finset.univ.image fun k => eB (x k)) ↔ η y = false := by
            have hiff := Finset.ext_iff.mp himg (eB.symm y)
            simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
            constructor
            · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
              rcases hiff.mp ⟨k, by simp⟩ with ⟨z, hz, hze⟩; exact (eB.symm.injective hze) ▸ hz
            · intro hy
              rcases hiff.mpr ⟨y, hy, rfl⟩ with ⟨k, hk⟩
              exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by rw [hk]; simp⟩
          dsimp only [cfgOf]
          by_cases hm : y ∈ (Finset.univ.image fun k => eB (x k))
          · rw [decide_eq_true hm, hmem.mp hm]; rfl
          · rw [decide_eq_false hm]; cases h1 : η y
            · exact absurd (hmem.mpr h1) hm
            · rfl
      rw [Finset.sum_congr rfl fun x hx => by
        have h1 := Finset.mem_filter.mp hx
        have h2 := (Finset.mem_filter.mp h1.1).2
        simp only [f, stateToParticle, ite_eq_left h2]
        rw [show (fun y => !decide (y ∈ Finset.univ.image fun k => eB (x k))) = cfgOf x from rfl, h1.2],
        Finset.sum_const, hset, card_inj_enum S hSc, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h : downCount B η = p
    · rw [ite_eq_left h, Real.norm_eq_abs, sq_abs]
    · rw [ite_eq_right h, hv η h, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num)]
  have henergy_eq : rawEnergyP f = 2 * (p.factorial : ℝ) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
    have : NeZero (l + 3) := ⟨by
      by_cases hne : B.Nonempty
      · rcases hne with ⟨x, hx⟩; have := (Finset.mem_filter.mp hx).2 0; have := hhi 0; omega
      · exact by have := hhi 0; omega⟩
    have hstep_tip : ∀ (u : Box3 L) (d : Fin 3) (hlt : (u d).val + 1 < L d),
        (eB (stepDir u d)).1 = ferroTip ((eB u).1, d) := fun u d hlt => by
      funext i; dsimp only [ferroTip]
      change ((a i + (stepDir u d i).val : ℕ) : ZMod (l + 3)) =
        ((a i + (u i).val : ℕ) : ZMod (l + 3)) + if i = d then 1 else 0
      by_cases hi : i = d
      · subst hi; rw [ite_eq_left rfl, stepDir_apply_self u i hlt]; push_cast; ring
      · rw [ite_eq_right hi, stepDir_apply_ne u d i hi, add_zero]
    have hswap_edge : ∀ (x : Fin p → Box3 L) (hx : Function.Injective x) (k : Fin p) (d : Fin 3)
        (hlt : (x k d).val + 1 < L d) (hfree : ∀ j, j ≠ k → x j ≠ stepDir (x k) d),
        cfgOf (Function.update x k (stepDir (x k) d)) =
          cfgOf x ∘ Equiv.swap (eB (x k)) (eB (stepDir (x k) d)) := fun x hx k d hlt hfree => by
      have hne_sw : eB (x k) ≠ eB (stepDir (x k) d) := fun h => by
        have := congr_arg Fin.val (congr_fun (eB.injective h) d)
        rw [stepDir_apply_self _ _ hlt] at this; dsimp at this; omega
      ext y; dsimp only [cfgOf, Function.comp]
      have hiff : (y ∈ Finset.univ.image fun j => eB (Function.update x k (stepDir (x k) d) j)) ↔
          (Equiv.swap (eB (x k)) (eB (stepDir (x k) d)) y ∈ Finset.univ.image fun j => eB (x j)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self] at hj
            rw [← hj, Equiv.swap_apply_right]; exact ⟨j, rfl⟩
          · simp only [Function.update_of_ne hjk] at hj
            have hne1 : y ≠ eB (x k) := fun h => hjk (hx (eB.injective (hj.trans h)))
            have hne2 : y ≠ eB (stepDir (x k) d) := fun h => hfree j hjk (eB.injective (hj.trans h))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact ⟨j, hj⟩
        · rintro ⟨j, hj⟩
          by_cases h1 : y = eB (x k)
          · subst h1; rw [Equiv.swap_apply_left] at hj
            exact absurd (eB.injective hj) (fun he => by
              by_cases hjk : j = k
              · subst hjk
                have := congr_arg Fin.val (congr_fun he d)
                rw [stepDir_apply_self _ _ hlt] at this; dsimp at this; omega
              · exact hfree j hjk he)
          · by_cases h2 : y = eB (stepDir (x k) d)
            · subst h2; exact ⟨k, by simp⟩
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hj
              have hjk : j ≠ k := fun h => h1 (by rw [← hj, h])
              exact ⟨j, by simp [Function.update_of_ne hjk, hj]⟩
      by_cases h : y ∈ Finset.univ.image fun j => eB (Function.update x k (stepDir (x k) d) j)
      · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
      · rw [decide_eq_false h, decide_eq_false (fun h' => h (hiff.mpr h'))]
    -- Compare term-by-term over `e ∈ boxEdges l a b_hi`!
    unfold graphHB
    rw [Matrix.sum_mulVec, dotProduct_sum, hE_eq,
      Finset.sum_image (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h =>
        Subtype.ext (ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h))))]
    have hRHS_e : ∀ (e : ferroE l) (he : e ∈ boxEdges l a b_hi),
        2 * (p.factorial : ℝ) * dotProduct v.ofLp ((edgeHB B ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩
          ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩).mulVec v.ofLp) =
        (p.factorial : ℝ) * ∑ η ∈ Finset.univ.filter (fun η : B → Bool =>
            downCount B η = p ∧ η ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ = false ∧
            η ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩ = true),
          (v.ofLp (η ∘ Equiv.swap ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩) - v.ofLp η) ^ 2 := by
      intro e he
      set uB : B := ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩
      set wB : B := ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩
      have hne_uw : uB ≠ wB := fun h => by
        have hlt := (Finset.mem_filter.mp he).2.2
        have hval := congr_arg Fin.val (congr_fun (congr_arg Subtype.val h) e.2)
        have htv : (ferroTip e e.2).val = (e.1 e.2).val + 1 := by
          have h1lt : 1 < l + 3 := by have := hhi e.2; omega
          simp only [ferroTip, ↓reduceIte, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt]
          rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (hhi e.2))]
        change (e.1 e.2).val = (ferroTip e e.2).val at hval; omega
      rw [edgeHB_quad_eq]
      let S01 := Finset.univ.filter fun η : B → Bool => downCount B η = p ∧ η uB = false ∧ η wB = true
      let S10 := Finset.univ.filter fun η : B → Bool => downCount B η = p ∧ η uB = true ∧ η wB = false
      have hsum_eq : ∑ η : B → Bool, (v.ofLp η - v.ofLp (η ∘ Equiv.swap uB wB)) ^ 2 =
          2 * ∑ η ∈ S01, (v.ofLp (η ∘ Equiv.swap uB wB) - v.ofLp η) ^ 2 := by
        have hdrop : ∑ η : B → Bool, (v.ofLp η - v.ofLp (η ∘ Equiv.swap uB wB)) ^ 2 =
            ∑ η ∈ S01 ∪ S10, (v.ofLp η - v.ofLp (η ∘ Equiv.swap uB wB)) ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun η _ hnot => ?_
          have hdc_sw : downCount B (η ∘ Equiv.swap uB wB) = downCount B η := by
            unfold downCount
            refine Finset.card_bij (fun x _ => Equiv.swap uB wB x)
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h => (Equiv.swap uB wB).injective h)
              (fun x hx => ⟨Equiv.swap uB wB x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hx).2⟩, by simp⟩)
          by_cases hdc : downCount B η = p
          · have hsame : η uB = η wB := by
              cases h1 : η uB <;> cases h2 : η wB
              · rfl
              · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdc, h1, h2⟩)) hnot
              · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdc, h1, h2⟩)) hnot
              · rfl
            have hfix : η ∘ Equiv.swap uB wB = η := funext fun z => by
              simp only [Function.comp, Equiv.swap_apply_def]
              split_ifs with h1 h2 <;> [subst h1; subst h2; rfl] <;> simp [hsame]
            rw [hfix, sub_self, zero_pow (by norm_num)]
          · rw [hv η hdc, hv _ (by rwa [hdc_sw]), sub_self, zero_pow (by norm_num)]
        have hdj : Disjoint S01 S10 := Finset.disjoint_left.mpr fun η h1 h2 => by
          have := (Finset.mem_filter.mp h1).2.2.1; have := (Finset.mem_filter.mp h2).2.2.1; simp_all
        have hsw_bij : ∑ η ∈ S10, (v.ofLp η - v.ofLp (η ∘ Equiv.swap uB wB)) ^ 2 =
            ∑ η ∈ S01, (v.ofLp (η ∘ Equiv.swap uB wB) - v.ofLp η) ^ 2 := by
          refine Finset.sum_bij (fun η _ => η ∘ Equiv.swap uB wB)
            (fun η hη => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [(Finset.mem_filter.mp hη).2.2.2], by simp [(Finset.mem_filter.mp hη).2.2.1]⟩)
            (fun η₁ _ η₂ _ h => funext fun z => by simpa using congr_fun h (Equiv.swap uB wB z))
            (fun η hη => ⟨η ∘ Equiv.swap uB wB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [(Finset.mem_filter.mp hη).2.2.2], by simp [(Finset.mem_filter.mp hη).2.2.1]⟩, funext fun z => by simp⟩)
            (fun η _ => by rw [show (η ∘ Equiv.swap uB wB) ∘ Equiv.swap uB wB = η from funext fun z => by simp])
          · unfold downCount
            rw [← (Finset.mem_filter.mp hη).2.1]
            refine Finset.card_bij (fun x _ => Equiv.swap uB wB x)
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h => (Equiv.swap uB wB).injective h)
              (fun x hx => ⟨Equiv.swap uB wB x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hx).2⟩, by simp⟩)
          · unfold downCount
            rw [← (Finset.mem_filter.mp hη).2.1]
            refine Finset.card_bij (fun x _ => Equiv.swap uB wB x)
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h => (Equiv.swap uB wB).injective h)
              (fun x hx => ⟨Equiv.swap uB wB x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hx).2⟩, by simp⟩)
        rw [hdrop, Finset.sum_union hdj, hsw_bij,
          show ∑ η ∈ S01, (v.ofLp η - v.ofLp (η ∘ Equiv.swap uB wB)) ^ 2 =
              ∑ η ∈ S01, (v.ofLp (η ∘ Equiv.swap uB wB) - v.ofLp η) ^ 2 from
            Finset.sum_congr rfl fun _ _ => by ring]
        ring
      rw [hsum_eq]; ring
    rw [Finset.mul_sum]
    have hRHS_eq1 : ∑ x ∈ (boxEdges l a b_hi).attach,
          2 * (p.factorial : ℝ) * dotProduct v.ofLp ((edgeHB B
            (match x with | ⟨e, he⟩ => ((⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ : B), (⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩ : B))).1
            (match x with | ⟨e, he⟩ => ((⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ : B), (⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩ : B))).2).mulVec v.ofLp) =
        ∑ q ∈ (boxEdges l a b_hi).attach, (p.factorial : ℝ) *
          ∑ η ∈ Finset.univ.filter (fun η : B → Bool =>
            downCount B η = p ∧ η ⟨q.1.1, (boxEdges_subset_endpoints hhi q.2).1⟩ = false ∧
            η ⟨ferroTip q.1, (boxEdges_subset_endpoints hhi q.2).2⟩ = true),
          (v.ofLp (η ∘ Equiv.swap ⟨q.1.1, (boxEdges_subset_endpoints hhi q.2).1⟩ ⟨ferroTip q.1, (boxEdges_subset_endpoints hhi q.2).2⟩) - v.ofLp η) ^ 2 :=
      Finset.sum_congr rfl fun q _ => by rcases q with ⟨e, he⟩; exact hRHS_e e he
    rw [hRHS_eq1]
    -- Fiberwise group `rawEnergyP f` by `(e, η)` using `activeDom.attach` (zero unreachable branch)!
    let activeDom : Finset ((Fin p × Fin 3) × (Fin p → Box3 L)) :=
      Finset.univ.filter fun q =>
        Function.Injective q.2 ∧ (q.2 q.1.1 q.1.2).val + 1 < L q.1.2 ∧
        ∀ j, j ≠ q.1.1 → q.2 j ≠ stepDir (q.2 q.1.1) q.1.2
    let tgtDom : Finset (Σ _ : {e : ferroE l // e ∈ boxEdges l a b_hi}, B → Bool) :=
      (boxEdges l a b_hi).attach.sigma fun e =>
        Finset.univ.filter fun η : B → Bool =>
          downCount B η = p ∧ η ⟨e.1.1, (boxEdges_subset_endpoints hhi e.2).1⟩ = false ∧
          η ⟨ferroTip e.1, (boxEdges_subset_endpoints hhi e.2).2⟩ = true
    let mapEdge : {q // q ∈ activeDom} → Σ _ : {e : ferroE l // e ∈ boxEdges l a b_hi}, B → Bool :=
      fun ⟨⟨⟨k, d⟩, x⟩, hq⟩ =>
        let hq' := (Finset.mem_filter.mp hq).2
        let he : ((eB (x k)).1, d) ∈ boxEdges l a b_hi := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (eB (x k)).2, by
            have hlt : a d + (x k d).val < b_hi d := by have := (x k d).isLt; dsimp only [L] at *; omega
            change ((eB (x k)).1 d).val + 1 < b_hi d
            rw [boxEquiv_val hhi (x k) d]; have h2 : (x k d).val + 1 < L d := hq'.2.1; dsimp only [L] at h2; omega⟩
        ⟨⟨((eB (x k)).1, d), he⟩, cfgOf x⟩
    have hLHS_eq : rawEnergyP f = ∑ q ∈ activeDom.attach,
        (f (Function.update q.1.2 q.1.1.1 (stepDir (q.1.2 q.1.1.1) q.1.1.2)) - f q.1.2) ^ 2 := by
      dsimp only [rawEnergyP]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
        show ∑ q ∈ activeDom.attach,
            (f (Function.update q.1.2 q.1.1.1 (stepDir (q.1.2 q.1.1.1) q.1.1.2)) - f q.1.2) ^ 2 =
          ∑ q ∈ activeDom,
            if Function.Injective q.2 ∧ (q.2 q.1.1 q.1.2).val + 1 < L q.1.2 ∧
                ∀ j, j ≠ q.1.1 → q.2 j ≠ stepDir (q.2 q.1.1) q.1.2
            then (f (Function.update q.2 q.1.1 (stepDir (q.2 q.1.1) q.1.2)) - f q.2) ^ 2 else 0 by
          rw [← Finset.sum_attach activeDom]; exact Finset.sum_congr rfl fun ⟨q, hq⟩ _ =>
            (ite_eq_left (Finset.mem_filter.mp hq).2).symm]
      have hfilt : (∑ q ∈ activeDom,
            if Function.Injective q.2 ∧ (q.2 q.1.1 q.1.2).val + 1 < L q.1.2 ∧
                ∀ j, j ≠ q.1.1 → q.2 j ≠ stepDir (q.2 q.1.1) q.1.2
            then (f (Function.update q.2 q.1.1 (stepDir (q.2 q.1.1) q.1.2)) - f q.2) ^ 2 else 0) =
          ∑ q : (Fin p × Fin 3) × (Fin p → Box3 L),
            if Function.Injective q.2 ∧ (q.2 q.1.1 q.1.2).val + 1 < L q.1.2 ∧
                ∀ j, j ≠ q.1.1 → q.2 j ≠ stepDir (q.2 q.1.1) q.1.2
            then (f (Function.update q.2 q.1.1 (stepDir (q.2 q.1.1) q.1.2)) - f q.2) ^ 2 else 0 := by
        refine Finset.sum_subset (Finset.subset_univ activeDom) fun q _ hnot => ?_
        rw [ite_eq_right fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
      rw [hfilt]
      rfl
    have hRHS_eq : ∑ e ∈ (boxEdges l a b_hi).attach, (p.factorial : ℝ) *
          ∑ η ∈ Finset.univ.filter (fun η : B → Bool =>
            downCount B η = p ∧ η ⟨e.1.1, (boxEdges_subset_endpoints hhi e.2).1⟩ = false ∧
            η ⟨ferroTip e.1, (boxEdges_subset_endpoints hhi e.2).2⟩ = true),
          (v.ofLp (η ∘ Equiv.swap ⟨e.1.1, (boxEdges_subset_endpoints hhi e.2).1⟩ ⟨ferroTip e.1, (boxEdges_subset_endpoints hhi e.2).2⟩) - v.ofLp η) ^ 2 =
        ∑ t ∈ tgtDom, (p.factorial : ℝ) *
          (v.ofLp (t.2 ∘ Equiv.swap ⟨t.1.1.1, (boxEdges_subset_endpoints hhi t.1.2).1⟩ ⟨ferroTip t.1.1, (boxEdges_subset_endpoints hhi t.1.2).2⟩) - v.ofLp t.2) ^ 2 := by
      rw [show tgtDom = (boxEdges l a b_hi).attach.sigma fun e =>
          Finset.univ.filter fun η : B → Bool =>
            downCount B η = p ∧ η ⟨e.1.1, (boxEdges_subset_endpoints hhi e.2).1⟩ = false ∧
            η ⟨ferroTip e.1, (boxEdges_subset_endpoints hhi e.2).2⟩ = true from rfl,
          Finset.sum_sigma]
      exact Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
    have hmaps : ∀ q ∈ activeDom.attach, mapEdge q ∈ tgtDom := fun ⟨⟨⟨k, d⟩, x⟩, hq⟩ _ => by
      have hq' := (Finset.mem_filter.mp hq).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hcfg_dc x hq'.1, ?_, ?_⟩⟩
      · change (!decide (⟨(eB (x k)).1, _⟩ ∈ Finset.univ.image fun j => eB (x j))) = false
        rw [Bool.not_eq_false', decide_eq_true_eq]
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      · change (!decide (⟨ferroTip ((eB (x k)).1, d), _⟩ ∈ Finset.univ.image fun j => eB (x j))) = true
        rw [Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_image]
        rintro ⟨j, _, hj⟩
        have ht_eq : (eB (stepDir (x k) d)).1 = ferroTip ((eB (x k)).1, d) := hstep_tip (x k) d hq'.2.1
        have hjeq : eB (x j) = eB (stepDir (x k) d) := Subtype.ext ((congr_arg Subtype.val hj).trans ht_eq.symm)
        have hxj := eB.injective hjeq
        by_cases hjk : j = k
        · subst hjk
          have := congr_arg Fin.val (congr_fun hxj d)
          rw [stepDir_apply_self _ _ hq'.2.1] at this; dsimp at this; omega
        · exact hq'.2.2 j hjk hxj
    rw [hLHS_eq, hRHS_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ⟨⟨e, he⟩, η⟩ ht => ?_
    have hη_mem := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).2
    have hval_eq : ∀ q ∈ activeDom.attach.filter (fun q => mapEdge q = ⟨⟨e, he⟩, η⟩),
        (f (Function.update q.1.2 q.1.1.1 (stepDir (q.1.2 q.1.1.1) q.1.1.2)) - f q.1.2) ^ 2 =
        (v.ofLp (η ∘ Equiv.swap ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩) - v.ofLp η) ^ 2 := by
      rintro ⟨⟨⟨k, d⟩, x⟩, hq⟩ hqf
      have hq' := (Finset.mem_filter.mp hq).2
      have hme := (Finset.mem_filter.mp hqf).2
      have he_eq : ((eB (x k)).1, d) = e := congr_arg Subtype.val (congr_arg Sigma.fst hme)
      have hcfg_eq : cfgOf x = η := by
        have := congr_arg Sigma.snd hme; dsimp [mapEdge] at this; exact this
      have hd_eq : d = e.2 := congr_arg Prod.snd he_eq
      have hu_eq : eB (x k) = ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ := Subtype.ext (congr_arg Prod.fst he_eq)
      have hw_eq : eB (stepDir (x k) d) = ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩ :=
        Subtype.ext ((hstep_tip (x k) d hq'.2.1).trans (by rw [he_eq]))
      have hinj_upd : Function.Injective (Function.update x k (stepDir (x k) d)) := fun j₁ j₂ hab => by
        by_cases h1 : j₁ = k <;> by_cases h2 : j₂ = k
        · rw [h1, h2]
        · subst h1; simp only [Function.update_self, Function.update_of_ne h2] at hab
          exact absurd hab.symm (hq'.2.2 j₂ h2)
        · subst h2; simp only [Function.update_self, Function.update_of_ne h1] at hab
          exact absurd hab (hq'.2.2 j₁ h1)
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hab; exact hq'.1 hab
      simp only [f, stateToParticle, ite_eq_left hq'.1, ite_eq_left hinj_upd]
      rw [show (fun y => !decide (y ∈ Finset.univ.image fun j => eB (x j))) = cfgOf x from rfl,
          show (fun y => !decide (y ∈ Finset.univ.image fun j => eB (Function.update x k (stepDir (x k) d) j))) =
            cfgOf (Function.update x k (stepDir (x k) d)) from rfl,
          hswap_edge x hq'.1 k d hq'.2.1 hq'.2.2, hu_eq, hw_eq, hcfg_eq]
    rw [Finset.sum_congr rfl hval_eq, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    let S := (Finset.univ.filter fun y : B => η y = false).image eB.symm
    have hSc : S.card = p := by rw [Finset.card_image_of_injective _ eB.symm.injective]; exact hη_mem.1
    have hu_in_S : eB.symm ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ ∈ S :=
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη_mem.2.1⟩, rfl⟩
    have hw_not_S : eB.symm ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩ ∉ S := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
      have := eB.symm.injective hye; subst this
      have hty := (Finset.mem_filter.mp hy).2
      have htrue : η ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩ = true := hη_mem.2.2
      rw [htrue] at hty; exact Bool.noConfusion hty
    rw [← card_inj_enum S hSc]
    refine Finset.card_bij (fun q _ => q.1.2)
      (fun ⟨⟨⟨k, d⟩, x⟩, hq⟩ hqf => by
        have hq' := (Finset.mem_filter.mp hq).2
        have hcfg_eq : cfgOf x = η := by have := congr_arg Sigma.snd (Finset.mem_filter.mp hqf).2; exact this
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.1, ?_⟩
        ext u; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨eB (x j), by rw [← hcfg_eq]; simp [cfgOf], by simp⟩
        · rintro ⟨y, hy, rfl⟩
          have hf : cfgOf x y = false := by rw [hcfg_eq, hy]
          simp only [cfgOf, Bool.not_eq_false', decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and] at hf
          rcases hf with ⟨j, hj⟩; exact ⟨j, by rw [← hj]; simp⟩)
      (fun ⟨⟨⟨k₁, d₁⟩, x₁⟩, h1⟩ hf1 ⟨⟨⟨k₂, d₂⟩, x₂⟩, h2⟩ hf2 hx_eq => by
        dsimp only at hx_eq; subst hx_eq
        have he1 : ((eB (x₁ k₁)).1, d₁) = e := congr_arg Subtype.val (congr_arg Sigma.fst (Finset.mem_filter.mp hf1).2)
        have he2 : ((eB (x₁ k₂)).1, d₂) = e := congr_arg Subtype.val (congr_arg Sigma.fst (Finset.mem_filter.mp hf2).2)
        have hd_eq : d₁ = d₂ := (congr_arg Prod.snd he1).trans (congr_arg Prod.snd he2).symm
        have hk_eq : k₁ = k₂ := (Finset.mem_filter.mp h1).2.1 (eB.injective (Subtype.ext ((congr_arg Prod.fst he1).trans (congr_arg Prod.fst he2).symm)))
        subst hd_eq; subst hk_eq; rfl)
      (fun x hx => by
        have hx' := (Finset.mem_filter.mp hx).2
        have hmem_u : eB.symm ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ ∈ Finset.univ.image x := hx'.2.symm ▸ hu_in_S
        rcases Finset.mem_image.mp hmem_u with ⟨k, _, hk⟩
        have he_x : eB (x k) = ⟨e.1, (boxEdges_subset_endpoints hhi he).1⟩ := by rw [hk]; simp
        have hlt_x : (x k e.2).val + 1 < L e.2 := by
          have hbe := (Finset.mem_filter.mp he).2.2
          have hxv : a e.2 + (x k e.2).val = (e.1 e.2).val := by
            have := congr_arg Fin.val (congr_fun (congr_arg Subtype.val he_x) e.2)
            change ((eB (x k)).1 e.2).val = (e.1 e.2).val at this
            rwa [boxEquiv_val hhi (x k) e.2] at this
          dsimp only [L]; omega
        have hstep_w : stepDir (x k) e.2 = eB.symm ⟨ferroTip e, (boxEdges_subset_endpoints hhi he).2⟩ :=
          eB.injective (Subtype.ext (by
            rw [hstep_tip (x k) e.2 hlt_x, show (eB (x k)).1 = e.1 from congr_arg Subtype.val he_x]; simp))
        have hfree_x : ∀ j, j ≠ k → x j ≠ stepDir (x k) e.2 := fun j _ hj =>
          hw_not_S (hx'.2 ▸ (hj.trans hstep_w ▸ Finset.mem_image_of_mem x (Finset.mem_univ j)))
        have hq_mem : ((k, e.2), x) ∈ activeDom := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1, hlt_x, hfree_x⟩
        have hcfg_x : cfgOf x = η := funext fun y => by
          have hiff : y ∈ (Finset.univ.image fun j => eB (x j)) ↔ η y = false := by
            have hfe := Finset.ext_iff.mp hx'.2 (eB.symm y)
            simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hfe
            exact ⟨fun hm => by
                rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
                rcases hfe.mp ⟨j, by rw [← hj]; simp⟩ with ⟨z, hz, hze⟩; exact (eB.symm.injective hze) ▸ hz,
              fun hy => by
                rcases hfe.mpr ⟨y, hy, rfl⟩ with ⟨j, hj⟩
                exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [hj]; simp⟩⟩
          dsimp only [cfgOf]
          by_cases hm : y ∈ (Finset.univ.image fun j => eB (x j))
          · rw [decide_eq_true hm, hiff.mp hm]; rfl
          · rw [decide_eq_false hm]; cases h1 : η y
            · exact absurd (hiff.mpr h1) hm
            · rfl
        refine ⟨⟨((k, e.2), x), hq_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
        exact Sigma.ext (Subtype.ext (Prod.ext (congr_arg Subtype.val he_x) rfl)) (heq_of_eq hcfg_x))
  exact ⟨hnorm_eq, henergy_eq⟩

/-! ### Part 6c-2: Coarse Averaging Map, Norm Lower Bound & Energy Upper Bound -/

/-- Variance identity on any nonempty finset: `∑_{x ∈ G} (f x - avg f)^2 = (2 |G|)^{-1} ∑_{x, y ∈ G} (f x - f y)^2`. -/
private lemma finset_var_eq_pair_sum {α : Type*} (G : Finset α) (hG : G.Nonempty) (f : α → ℝ) :
    let avg := (G.card : ℝ)⁻¹ * ∑ x ∈ G, f x
    ∑ x ∈ G, (f x - avg) ^ 2 = (2 * (G.card : ℝ))⁻¹ * ∑ x ∈ G, ∑ y ∈ G, (f x - f y) ^ 2 := by
  intro avg
  have hc_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hG)
  have hzero : ∑ x ∈ G, (f x - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; dsimp only [avg]; field_simp [hc_pos.ne']; ring
  have hexp : ∑ x ∈ G, ∑ y ∈ G, (f x - f y) ^ 2 = 2 * (G.card : ℝ) * ∑ x ∈ G, (f x - avg) ^ 2 := by
    have hpt : ∀ x y, (f x - f y) ^ 2 = (f x - avg) ^ 2 - 2 * (f x - avg) * (f y - avg) + (f y - avg) ^ 2 :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hcross : ∑ x ∈ G, 2 * (f x - avg) * ∑ y ∈ G, (f y - avg) = 0 := by
      simp [hzero]
    rw [hcross]; ring
  rw [hexp]; field_simp [hc_pos.ne']

/-- Clean cardinality lower bound for `GoodCubeConf s p c`: `|Good c| ≥ s^{3p} / 2`. -/
lemma goodCube_card_lb {L G : Fin 3 → ℕ} {s p : ℕ} (hp : 1 ≤ p)
    (hs : 4 * p * p * (4 * p + 5) ^ 3 ≤ s) (hGs : ∀ i, G i * s ≤ L i) (c : Fin p → GridPt G) :
    ((s : ℝ) ^ (3 * p)) / 2 ≤ (((Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)).card : ℝ) := by
  let Qp := Fintype.piFinset fun k : Fin p => coarseCube s hGs (c k)
  let Bad := Qp.filter fun x => ∃ j₁ j₂ : Fin p, j₁ ≠ j₂ ∧ distInf (x j₁) (x j₂) ≤ 2 * (p + 1)
  let Good : Finset (Fin p → Box3 L) := Finset.univ.filter (GoodCubeConf s p c)
  have hQ_card : Qp.card = s ^ (3 * p) := by
    rw [Fintype.card_piFinset]; simp_rw [coarseCube_card s hGs]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hpart : Qp = Good ∪ Bad := by
    ext x; simp only [Good, Bad, Qp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, GoodCubeConf]
    constructor
    · intro hx; by_cases hb : ∃ j₁ j₂ : Fin p, j₁ ≠ j₂ ∧ distInf (x j₁) (x j₂) ≤ 2 * (p + 1)
      · exact Or.inr ⟨hx, hb⟩
      · push Not at hb; exact Or.inl ⟨fun k => (Finset.mem_filter.mp (hx k)).2, hb⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx k⟩
      · exact hx
  have hbad_le : Bad.card ≤ p * p * (4 * p + 5) ^ 3 * s ^ (3 * (p - 1)) := by
    simpa [show 2 * (2 * (p + 1)) + 1 = 4 * p + 5 by ring] using card_cube_bad_le s hGs p (2 * (p + 1)) c
  have hs_pos : 0 < s := by
    have : 1 ≤ 4 * p * p * (4 * p + 5) ^ 3 := by
      have : 1 ≤ (4 * p + 5) ^ 3 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    omega
  have h2bad : 2 * Bad.card ≤ s ^ (3 * p) := by
    have hpow : s ^ (3 * p) = s ^ 3 * s ^ (3 * (p - 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have h1 : 2 * (p * p * (4 * p + 5) ^ 3) ≤ s ^ 3 := by
      calc 2 * (p * p * (4 * p + 5) ^ 3) ≤ 4 * (p * p * (4 * p + 5) ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * p * p * (4 * p + 5) ^ 3 := by ring
        _ ≤ s := hs
        _ ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    calc 2 * Bad.card ≤ 2 * (p * p * (4 * p + 5) ^ 3 * s ^ (3 * (p - 1))) := Nat.mul_le_mul_left 2 hbad_le
      _ = 2 * (p * p * (4 * p + 5) ^ 3) * s ^ (3 * (p - 1)) := by ring
      _ ≤ s ^ 3 * s ^ (3 * (p - 1)) := Nat.mul_le_mul_right _ h1
  have hsum_le : s ^ (3 * p) ≤ Good.card + Bad.card := by
    rw [← hQ_card, hpart]; exact Finset.card_union_le _ _
  have hnat : s ^ (3 * p) ≤ 2 * Good.card := by omega
  have hr : (s : ℝ) ^ (3 * p) ≤ 2 * (Good.card : ℝ) := by exact_mod_cast hnat
  linarith

/-- Bad-ray count inside one coarse step `c → c' = step c k d`:
number of `x ∈ Good c` failing the clean straight-line step along axis `d` is `≤ p * (2 * (4p + 5)^3 + s) * s^{3(p-1)}`. -/
private lemma card_step_bad_le {L G : Fin 3 → ℕ} {s p : ℕ} (hp : 1 ≤ p) (hGs : ∀ i, G i * s ≤ L i)
    (c : Fin p → GridPt G) (k : Fin p) (d : Fin 3) (hlt : (c k d).val + 1 < G d)
    (fwd : Bool) :
    let c' := Function.update c k (Function.update (c k) d ⟨(c k d).val + 1, hlt⟩)
    let Good := Finset.univ.filter fun x : Fin p → Box3 L => GoodCubeConf s p c x
    let Good' := Finset.univ.filter fun x : Fin p → Box3 L => GoodCubeConf s p c' x
    let Sclean := Good.filter fun x =>
      ∃ ht : (x k d).val + s < L d,
        let z' := setCoord (x k) d ((x k d).val + s) ht
        (∀ j, j ≠ k → 2 * (p + 1) < distInf z' (x j)) ∧
        (∀ j, j ≠ k → ∀ t : ℕ, t < s → ∀ ht' : (x k d).val + t < L d,
          setCoord (x k) d ((x k d).val + t) ht' ≠ x j)
    (if fwd then (Good \ Sclean).card else
      (Good' \ Sclean.image (fun x =>
        if h : (x k d).val + s < L d then Function.update x k (setCoord (x k) d ((x k d).val + s) h) else x)).card) ≤
      p * (2 * (4 * p + 5) ^ 3 + s) * s ^ (3 * (p - 1)) := by
  intro c' Good Good' Sclean
  have hQ_bd : ∀ (j : Fin p) (i : Fin 3), ((c j i).val + 1) * s ≤ L i := fun j i =>
    (Nat.mul_le_mul_right s (c j i).isLt).trans (hGs i)
  have hQ'_bd : ∀ (i : Fin 3), ((c' k i).val + 1) * s ≤ L i := fun i =>
    (Nat.mul_le_mul_right s (c' k i).isLt).trans (hGs i)
  have hshift_fwd : ∀ x ∈ Good, (x k d).val + s < L d := fun x hx => by
    have h1 := ((Finset.mem_filter.mp hx).2.1 k d).2
    have h2 : ((c k d).val + 1) * s + s ≤ L d := by
      have := Nat.mul_le_mul_right s (show (c k d).val + 2 ≤ G d by omega)
      calc ((c k d).val + 1) * s + s = ((c k d).val + 2) * s := by ring
        _ ≤ G d * s := this
        _ ≤ L d := hGs d
    omega
  have hshift_bwd : ∀ x' ∈ Good', s ≤ (x' k d).val := fun x' hx' => by
    have h1 := ((Finset.mem_filter.mp hx').2.1 k d).1
    have h2 : (c' k d).val = (c k d).val + 1 := by simp [c']
    rw [h2, Nat.add_mul, one_mul] at h1; omega
  have hother_card : (Fintype.piFinset fun m : {m : Fin p // m ≠ k} => coarseCube s hGs (c m.1)).card =
      s ^ (3 * (p - 1)) := by
    rw [Fintype.card_piFinset]; simp_rw [coarseCube_card s hGs]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ← pow_mul]
  let Qother := Fintype.piFinset fun m : {m : Fin p // m ≠ k} => coarseCube s hGs (c m.1)
  let badZ (src : Fin p → GridPt G) (y : {m : Fin p // m ≠ k} → Box3 L) (j : {m : Fin p // m ≠ k}) : Finset (Box3 L) :=
    if fwd then
      ((coarseCube s hGs (src k)).filter fun z =>
        (∃ ht : (z d).val + s < L d, distInf (setCoord z d ((z d).val + s) ht) (y j) ≤ 2 * (p + 1)) ∨
        (∃ t : ℕ, t < s ∧ ∃ ht : (z d).val + t < L d, setCoord z d ((z d).val + t) ht = y j))
    else
      ((coarseCube s hGs (src k)).filter fun z =>
        (s ≤ (z d).val ∧ distInf (setCoord z d ((z d).val - s) (by have := (z d).isLt; omega)) (y j) ≤ 2 * (p + 1)) ∨
        (∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ t ≤ (z d).val ∧ setCoord z d ((z d).val - t) (by have := (z d).isLt; omega) = y j))
  have hbadZ_card : ∀ (src : Fin p → GridPt G) y j, (badZ src y j).card ≤ (4 * p + 5) ^ 3 + s := fun src y j => by
    have hball_le : ∀ (u0 : Box3 L) (A : Finset (Box3 L)),
        (∀ z ∈ A, distInf z u0 ≤ 2 * (p + 1)) → A.card ≤ (4 * p + 5) ^ 3 := fun u0 A hA =>
      (Finset.card_le_card fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA z hz⟩).trans
        (by simpa [show 2 * (2 * (p + 1)) + 1 = 4 * p + 5 by ring] using card_box_within u0 (2 * (p + 1)))
    dsimp only [badZ]; split_ifs with hf
    · let A1 := (coarseCube s hGs (src k)).filter fun z =>
        ∃ ht : (z d).val + s < L d, distInf (setCoord z d ((z d).val + s) ht) (y j) ≤ 2 * (p + 1)
      let A2 := (coarseCube s hGs (src k)).filter fun z =>
        ∃ t : ℕ, t < s ∧ ∃ ht : (z d).val + t < L d, setCoord z d ((z d).val + t) ht = y j
      have hc1 : A1.card ≤ (4 * p + 5) ^ 3 := by
        let f1 : Box3 L → Box3 L := fun z => if h : (z d).val + s < L d then setCoord z d ((z d).val + s) h else z
        have hinj1 : Set.InjOn f1 ↑A1 := fun z₁ h1 z₂ h2 heq => by
          rcases (Finset.mem_filter.mp h1).2 with ⟨ht1, _⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨ht2, _⟩
          simp only [f1, dite_eq_left ht1, dite_eq_left ht2] at heq
          funext i; by_cases hi : i = d
          · subst hi; have := congr_arg Fin.val (congr_fun heq i)
            simp only [setCoord_self] at this; exact Fin.ext (by omega)
          · have := congr_fun heq i; simpa [setCoord, hi] using this
        rw [← Finset.card_image_of_injOn hinj1]
        refine hball_le (y j) _ fun w hw => ?_
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases (Finset.mem_filter.mp hz).2 with ⟨ht, hd⟩
        simpa [f1, dite_eq_left ht] using hd
      have hc2 : A2.card ≤ s := by
        have hsub2 : A2.image (fun z => (y j d).val - (z d).val) ⊆ Finset.range s := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
          rcases (Finset.mem_filter.mp hz).2 with ⟨t, ht_lt, ht_bd, heq⟩
          have hd_eq : (z d).val + t = (y j d).val := by
            have := congr_arg Fin.val (congr_fun heq d); simpa [setCoord_self] using this
          exact Finset.mem_range.mpr (by omega)
        have hinj2 : Set.InjOn (fun z : Box3 L => (y j d).val - (z d).val) ↑A2 := fun z₁ h1 z₂ h2 heq => by
          dsimp only at heq
          rcases (Finset.mem_filter.mp h1).2 with ⟨t₁, _, ht1, eq1⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨t₂, _, ht2, eq2⟩
          have hd1 : (z₁ d).val + t₁ = (y j d).val := by have := congr_arg Fin.val (congr_fun eq1 d); simpa [setCoord_self] using this
          have hd2 : (z₂ d).val + t₂ = (y j d).val := by have := congr_arg Fin.val (congr_fun eq2 d); simpa [setCoord_self] using this
          funext i; by_cases hi : i = d
          · subst hi; exact Fin.ext (by omega)
          · have e1 := congr_fun eq1 i; have e2 := congr_fun eq2 i
            simp only [setCoord, Function.update_of_ne hi] at e1 e2; exact e1.trans e2.symm
        exact (Finset.card_image_of_injOn hinj2).symm.le.trans ((Finset.card_le_card hsub2).trans_eq (Finset.card_range s))
      have hcov : ((coarseCube s hGs (src k)).filter fun z =>
          (∃ ht : (z d).val + s < L d, distInf (setCoord z d ((z d).val + s) ht) (y j) ≤ 2 * (p + 1)) ∨
          (∃ t : ℕ, t < s ∧ ∃ ht : (z d).val + t < L d, setCoord z d ((z d).val + t) ht = y j)) ⊆ A1 ∪ A2 :=
        fun z hz => by
          have hz' := Finset.mem_filter.mp hz
          rcases hz'.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz'.1, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz'.1, h2⟩)
      exact (Finset.card_le_card hcov).trans ((Finset.card_union_le A1 A2).trans (Nat.add_le_add hc1 hc2))
    · let A1 := (coarseCube s hGs (src k)).filter fun z =>
        s ≤ (z d).val ∧ distInf (setCoord z d ((z d).val - s) (by have := (z d).isLt; omega)) (y j) ≤ 2 * (p + 1)
      let A2 := (coarseCube s hGs (src k)).filter fun z =>
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ t ≤ (z d).val ∧ setCoord z d ((z d).val - t) (by have := (z d).isLt; omega) = y j
      have hc1 : A1.card ≤ (4 * p + 5) ^ 3 := by
        let f1 : Box3 L → Box3 L := fun z => setCoord z d ((z d).val - s) (by have := (z d).isLt; omega)
        have hinj1 : Set.InjOn f1 ↑A1 := fun z₁ h1 z₂ h2 heq => by
          have hs1 := (Finset.mem_filter.mp h1).2.1; have hs2 := (Finset.mem_filter.mp h2).2.1
          funext i; by_cases hi : i = d
          · subst hi; have := congr_arg Fin.val (congr_fun heq i)
            simp only [f1, setCoord_self] at this; exact Fin.ext (by omega)
          · have := congr_fun heq i; simpa [f1, setCoord, hi] using this
        rw [← Finset.card_image_of_injOn hinj1]
        refine hball_le (y j) _ fun w hw => ?_
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        exact (Finset.mem_filter.mp hz).2.2
      have hc2 : A2.card ≤ s := by
        have hsub2 : A2.image (fun z => (z d).val - (y j d).val - 1) ⊆ Finset.range s := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
          rcases (Finset.mem_filter.mp hz).2 with ⟨t, ht1, hts, htz, heq⟩
          have hd_eq : (z d).val - t = (y j d).val := by have := congr_arg Fin.val (congr_fun heq d); simpa [setCoord_self] using this
          exact Finset.mem_range.mpr (by omega)
        have hinj2 : Set.InjOn (fun z : Box3 L => (z d).val - (y j d).val - 1) ↑A2 := fun z₁ h1 z₂ h2 heq => by
          dsimp only at heq
          rcases (Finset.mem_filter.mp h1).2 with ⟨t₁, ht1, _, htz1, eq1⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨t₂, ht2, _, htz2, eq2⟩
          have hd1 : (z₁ d).val - t₁ = (y j d).val := by have := congr_arg Fin.val (congr_fun eq1 d); simpa [setCoord_self] using this
          have hd2 : (z₂ d).val - t₂ = (y j d).val := by have := congr_arg Fin.val (congr_fun eq2 d); simpa [setCoord_self] using this
          funext i; by_cases hi : i = d
          · subst hi; exact Fin.ext (by omega)
          · have e1 := congr_fun eq1 i; have e2 := congr_fun eq2 i
            simp only [setCoord, Function.update_of_ne hi] at e1 e2; exact e1.trans e2.symm
        exact (Finset.card_image_of_injOn hinj2).symm.le.trans ((Finset.card_le_card hsub2).trans_eq (Finset.card_range s))
      have hcov : ((coarseCube s hGs (src k)).filter fun z =>
          (s ≤ (z d).val ∧ distInf (setCoord z d ((z d).val - s) (by have := (z d).isLt; omega)) (y j) ≤ 2 * (p + 1)) ∨
          (∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ t ≤ (z d).val ∧ setCoord z d ((z d).val - t) (by have := (z d).isLt; omega) = y j)) ⊆ A1 ∪ A2 :=
        fun z hz => by
          have hz' := Finset.mem_filter.mp hz
          rcases hz'.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz'.1, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz'.1, h2⟩)
      exact (Finset.card_le_card hcov).trans ((Finset.card_union_le A1 A2).trans (Nat.add_le_add hc1 hc2))
  let src := if fwd then c else c'
  let emb : (Σ _ : {m : Fin p // m ≠ k} → Box3 L, Box3 L) → (Fin p → Box3 L) :=
    fun ⟨y, z⟩ m => if hm : m = k then z else y ⟨m, hm⟩
  have hcov : (if fwd then (Good \ Sclean) else
      (Good' \ Sclean.image (fun x =>
        if h : (x k d).val + s < L d then Function.update x k (setCoord (x k) d ((x k d).val + s) h) else x))) ⊆
      (Qother.sigma fun y => Finset.univ.biUnion fun j : {m : Fin p // m ≠ k} => badZ src y j).image emb := by
    intro x hx; cases fwd
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff] at hx
      have hxG := (Finset.mem_filter.mp hx.1).2
      have hnot := hx.2
      let y : {m : Fin p // m ≠ k} → Box3 L := fun m => x m.1
      have hyQ : y ∈ Qother := Fintype.mem_piFinset.mpr fun m =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c', Function.update_of_ne m.2] using hxG.1 m.1⟩
      have hsb : s ≤ (x k d).val := hshift_bwd x hx.1
      let z0 : Box3 L := setCoord (x k) d ((x k d).val - s) (by have := (x k d).isLt; omega)
      have hz0_cube : z0 ∈ coarseCube s hGs (c k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        by_cases hi : i = d
        · subst hi; change (c k i).val * s ≤ (setCoord (x k) i ((x k i).val - s) _ i).val ∧
            (setCoord (x k) i ((x k i).val - s) _ i).val < ((c k i).val + 1) * s
          rw [setCoord_self]; dsimp only
          have h1 := hxG.1 k i; have h2 : (c' k i).val = (c k i).val + 1 := by simp [c']
          rw [h2] at h1; simp only [Nat.add_mul, one_mul] at h1 ⊢; omega
        · have := hxG.1 k i; simp [z0, setCoord, hi]; simpa [c', Function.update_of_ne hi] using this⟩
      have hbad_j : ∃ j : {m : Fin p // m ≠ k}, x k ∈ badZ c' y j := by
        by_contra hok; push Not at hok
        let x0 : Fin p → Box3 L := Function.update x k z0
        have hx0_G : x0 ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun m i => by
            by_cases hm : m = k
            · subst hm; simp only [x0, Function.update_self]; exact (Finset.mem_filter.mp hz0_cube).2 i
            · simp only [x0, Function.update_of_ne hm]; simpa [c', Function.update_of_ne hm] using hxG.1 m i,
          fun j₁ j₂ hne => by
            by_cases h1 : j₁ = k
            · subst h1; simp only [x0, Function.update_self, Function.update_of_ne (Ne.symm hne)]
              by_contra hle; push Not at hle
              exact hok ⟨j₂, Ne.symm hne⟩ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG.1 j₁⟩,
                Or.inl ⟨hsb, hle⟩⟩)
            · by_cases h2 : j₂ = k
              · subst h2; simp only [x0, Function.update_self, Function.update_of_ne h1]
                by_contra hle; push Not at hle; rw [distInf_symm] at hle
                exact hok ⟨j₁, h1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG.1 j₂⟩,
                  Or.inl ⟨hsb, hle⟩⟩)
              · simp only [x0, Function.update_of_ne h1, Function.update_of_ne h2]; exact hxG.2 j₁ j₂ hne⟩
        have hht : (x0 k d).val + s < L d := by
          have : (x0 k d).val = (x k d).val - s := by simp [x0, z0, setCoord]
          have := (x k d).isLt; omega
        have hz'_eq : setCoord (x0 k) d ((x0 k d).val + s) hht = x k := funext fun i => by
          by_cases hi : i = d
          · subst hi; rw [setCoord_self]
            have : (x0 k i).val = (x k i).val - s := by simp [x0, z0, setCoord]
            exact Fin.ext (by dsimp only; omega)
          · simp [x0, z0, setCoord, hi]
        have hx0_clean : x0 ∈ Sclean := Finset.mem_filter.mpr ⟨hx0_G, hht,
          fun j hj => by rw [hz'_eq]; simpa [x0, Function.update_of_ne hj] using hxG.2 k j hj.symm,
          fun j hj t ht ht' heq => by
            apply hok ⟨j, hj⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG.1 k⟩,
              Or.inr ⟨s - t, by omega, by omega, by omega, ?_⟩⟩
            have : setCoord (x k) d ((x k d).val - (s - t)) (by have := (x k d).isLt; omega) =
                setCoord (x0 k) d ((x0 k d).val + t) ht' := funext fun i => by
              by_cases hi : i = d
              · subst hi; rw [setCoord_self, setCoord_self]
                have : (x0 k i).val = (x k i).val - s := by simp [x0, z0, setCoord]
                exact Fin.ext (by dsimp only; omega)
              · simp [x0, z0, setCoord, hi]
            rw [this, heq]; simp [x0, y, Function.update_of_ne hj]⟩
        apply hnot; refine Finset.mem_image.mpr ⟨x0, hx0_clean, ?_⟩
        rw [dite_eq_left hht, hz'_eq]; funext m; by_cases hm : m = k
        · subst hm; simp
        · simp [x0, Function.update_of_ne hm]
      rcases hbad_j with ⟨j, hj⟩
      refine Finset.mem_image.mpr ⟨⟨y, x k⟩, Finset.mem_sigma.mpr ⟨hyQ, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa [src, badZ] using hj⟩⟩,
        funext fun m => by dsimp only [emb, y]; split_ifs with h <;> [rw [h]; rfl]⟩
    · simp only [↓reduceIte, Finset.mem_sdiff] at hx
      have hxG := (Finset.mem_filter.mp hx.1).2
      have hnot := hx.2
      have hht := hshift_fwd x hx.1
      let y : {m : Fin p // m ≠ k} → Box3 L := fun m => x m.1
      have hyQ : y ∈ Qother := Fintype.mem_piFinset.mpr fun m => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG.1 m.1⟩
      have hbad_j : ∃ j : {m : Fin p // m ≠ k}, x k ∈ badZ c y j := by
        by_contra hok; push Not at hok
        apply hnot; refine Finset.mem_filter.mpr ⟨hx.1, hht, fun j hj => ?_, fun j hj t ht ht' heq => ?_⟩
        · by_contra hle; push Not at hle
          exact hok ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG.1 k⟩, Or.inl ⟨hht, hle⟩⟩)
        · exact hok ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG.1 k⟩, Or.inr ⟨t, ht, ht', heq⟩⟩)
      rcases hbad_j with ⟨j, hj⟩
      refine Finset.mem_image.mpr ⟨⟨y, x k⟩, Finset.mem_sigma.mpr ⟨hyQ, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa [src, badZ] using hj⟩⟩,
        funext fun m => by dsimp only [emb, y]; split_ifs with h <;> [rw [h]; rfl]⟩
  have hcard_if : (if fwd then (Good \ Sclean).card else
      (Good' \ Sclean.image (fun x =>
        if h : (x k d).val + s < L d then Function.update x k (setCoord (x k) d ((x k d).val + s) h) else x)).card) =
      (if fwd then (Good \ Sclean) else
        (Good' \ Sclean.image (fun x =>
          if h : (x k d).val + s < L d then Function.update x k (setCoord (x k) d ((x k d).val + s) h) else x))).card := by
    cases fwd <;> rfl
  rw [hcard_if]
  calc _ ≤ ((Qother.sigma fun y => Finset.univ.biUnion fun j : {m : Fin p // m ≠ k} => badZ src y j).image emb).card :=
          Finset.card_le_card hcov
    _ ≤ (Qother.sigma fun y => Finset.univ.biUnion fun j : {m : Fin p // m ≠ k} => badZ src y j).card := Finset.card_image_le
    _ = ∑ y ∈ Qother, (Finset.univ.biUnion fun j : {m : Fin p // m ≠ k} => badZ src y j).card := Finset.card_sigma _ _
    _ ≤ ∑ y ∈ Qother, ∑ j : {m : Fin p // m ≠ k}, (badZ src y j).card := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Qother, ∑ _j : {m : Fin p // m ≠ k}, ((4 * p + 5) ^ 3 + s) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => hbadZ_card src y j
    _ ≤ Qother.card * (p * (2 * (4 * p + 5) ^ 3 + s)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique, smul_eq_mul]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = p * (2 * (4 * p + 5) ^ 3 + s) * s ^ (3 * (p - 1)) := by rw [hother_card, mul_comm]

/-- Extracted variance bound on `GoodCubeConf s p c` from `cube_poincare_le` and `goodCube_card_lb`. -/
lemma cube_var_bd {L G : Fin 3 → ℕ} {s p : ℕ}
    (hp : 1 ≤ p) (hs_poinc : 20 * p * p ≤ s) (hs_good : 4 * p * p * (4 * p + 5) ^ 3 ≤ s)
    (hGs : ∀ i, G i * s ≤ L i) (d0 : Fin p → GridPt G) (f : (Fin p → Box3 L) → ℝ) :
    let Gd0 := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p d0)
    let Qp0 := Fintype.piFinset fun j : Fin p => coarseCube s hGs (d0 j)
    let avg0 := (Gd0.card : ℝ)⁻¹ * ∑ x ∈ Gd0, f x
    ∑ x ∈ Gd0, (f x - avg0) ^ 2 ≤ 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * rawEnergyOn f Qp0 := by
  intro Gd0 Qp0 avg0
  have hs_pos : 0 < s := by nlinarith
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hG0_lb : (s : ℝ) ^ (3 * p) / 2 ≤ (Gd0.card : ℝ) := goodCube_card_lb hp hs_good hGs d0
  have hG0_pos : (0 : ℝ) < (Gd0.card : ℝ) := lt_of_lt_of_le (by positivity) hG0_lb
  rw [finset_var_eq_pair_sum Gd0 (Finset.card_pos.mp (by exact_mod_cast hG0_pos)) f]
  have hpoinc := cube_poincare_le hp hs_poinc hGs d0 f
  have hraw_nn : 0 ≤ rawEnergyOn f Qp0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeDiffSq_nonneg _ _ _ _
  have hinv_le : (2 * (Gd0.card : ℝ))⁻¹ ≤ ((s : ℝ) ^ (3 * p))⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  have hpow_sp : (s : ℝ) ^ (3 * p + 2) = (s : ℝ) ^ (3 * p) * (s : ℝ) ^ 2 := by rw [pow_add]
  calc (2 * (Gd0.card : ℝ))⁻¹ * ∑ x ∈ Gd0, ∑ y ∈ Gd0, (f x - f y) ^ 2
      ≤ (2 * (Gd0.card : ℝ))⁻¹ * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 2) * rawEnergyOn f Qp0) :=
          mul_le_mul_of_nonneg_left hpoinc (inv_nonneg.mpr (by linarith))
    _ ≤ ((s : ℝ) ^ (3 * p))⁻¹ * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ (3 * p + 2) * rawEnergyOn f Qp0) :=
          mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (by positivity) hraw_nn)
    _ = 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * rawEnergyOn f Qp0 := by
          rw [hpow_sp]; field_simp [hs_r_pos.ne']

/-- Extracted fiber-multiplicity bound (`≤ s`) for the main step-difference sum in `coarse_dir_energy_le`. -/
private lemma coarse_dir_main_sum {L G : Fin 3 → ℕ} {s p : ℕ} (hGs : ∀ i, G i * s ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) (k : Fin p) (d : Fin 3)
    (activeC : Finset (Fin p → GridPt G))
    (ScleanOf : (Fin p → GridPt G) → Finset (Fin p → Box3 L))
    (hgood : ∀ c x, x ∈ ScleanOf c → x ∈ (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c))
    (hbd : ∀ c x, x ∈ ScleanOf c → (x k d).val + s < L d) :
    ∑ c ∈ activeC, ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
      (if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0) ≤
      (s : ℝ) * ∑ w : Fin p → Box3 L, edgeDiffSq f w k d := by
  let dom := (activeC.sigma ScleanOf).product (Finset.range s)
  let posOf : (Σ _ : Fin p → GridPt G, Fin p → Box3 L) × ℕ → (Fin p → Box3 L) :=
    fun ⟨⟨_, x⟩, t⟩ => if ht : (x k d).val + t < L d then Function.update x k (setCoord (x k) d ((x k d).val + t) ht) else x
  have hLHS : ∑ c ∈ activeC, ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
      (if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0) =
      ∑ q ∈ dom, if q.2 < s ∧ (q.1.2 k d).val + q.2 < L d then edgeDiffSq f (posOf q) k d else 0 := by
    symm; dsimp only [dom]; rw [Finset.product_eq_sprod, Finset.sum_product]
    rw [Finset.sum_sigma (s := activeC) (t := ScleanOf) (f := fun q => ∑ t ∈ Finset.range s,
      if t < s ∧ (q.2 k d).val + t < L d then edgeDiffSq f (posOf (q, t)) k d else 0)]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t ht => ?_
    have hts : t < s := Finset.mem_range.mp ht
    by_cases hbx : (x k d).val + t < L d
    · simp [hts, hbx, posOf]
    · simp [hts, hbx]
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to (s := dom) (t := Finset.univ) (g := posOf) (fun _ _ => Finset.mem_univ _),
      Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  calc ∑ q ∈ dom.filter (fun q => posOf q = w),
          (if q.2 < s ∧ (q.1.2 k d).val + q.2 < L d then edgeDiffSq f (posOf q) k d else 0)
      ≤ ∑ _q ∈ dom.filter (fun q => posOf q = w), edgeDiffSq f w k d :=
          Finset.sum_le_sum fun q hq => by
            rw [(Finset.mem_filter.mp hq).2]
            split_ifs <;> [exact le_rfl; exact edgeDiffSq_nonneg _ _ _ _]
    _ = ((dom.filter fun q => posOf q = w).card : ℝ) * edgeDiffSq f w k d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s : ℝ) * edgeDiffSq f w k d := by
          refine mul_le_mul_of_nonneg_right ?_ (edgeDiffSq_nonneg _ _ _ _)
          have hcard : (dom.filter fun q => posOf q = w).card ≤ s := by
            have hsub : (dom.filter fun q => posOf q = w).image Prod.snd ⊆ Finset.range s := fun t ht => by
              rcases Finset.mem_image.mp ht with ⟨q, hq, rfl⟩
              exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
            have hinj : Set.InjOn (Prod.snd : ((Σ _ : Fin p → GridPt G, Fin p → Box3 L) × ℕ) → ℕ)
                ↑(dom.filter fun q => posOf q = w) := fun q₁ h1 q₂ h2 ht_eq => by
              have hq1 := (Finset.mem_filter.mp h1).1; have hq2 := (Finset.mem_filter.mp h2).1
              have hp1 := (Finset.mem_filter.mp h1).2; have hp2 := (Finset.mem_filter.mp h2).2
              have hm1 := (Finset.mem_sigma.mp (Finset.mem_product.mp hq1).1).2
              have hm2 := (Finset.mem_sigma.mp (Finset.mem_product.mp hq2).1).2
              have hx1 := (Finset.mem_filter.mp (hgood q₁.1.1 q₁.1.2 hm1)).2.1
              have hx2 := (Finset.mem_filter.mp (hgood q₂.1.1 q₂.1.2 hm2)).2.1
              have hbd1 := hbd q₁.1.1 q₁.1.2 hm1
              have hbd2 := hbd q₂.1.1 q₂.1.2 hm2
              have hts1 := Finset.mem_range.mp (Finset.mem_product.mp hq1).2
              have hts2 := Finset.mem_range.mp (Finset.mem_product.mp hq2).2
              have ht1 : (q₁.1.2 k d).val + q₁.2 < L d := by omega
              have ht2 : (q₂.1.2 k d).val + q₂.2 < L d := by omega
              have heq_p : Function.update q₁.1.2 k (setCoord (q₁.1.2 k) d ((q₁.1.2 k d).val + q₁.2) ht1) =
                  Function.update q₂.1.2 k (setCoord (q₂.1.2 k) d ((q₂.1.2 k d).val + q₂.2) ht2) := by
                have := hp1.trans hp2.symm; simpa [posOf, dite_eq_left ht1, dite_eq_left ht2] using this
              have hx_eq : q₁.1.2 = q₂.1.2 := funext fun m => by
                by_cases hm : m = k
                · subst hm; have hkm := congr_fun heq_p m; simp only [Function.update_self] at hkm
                  funext i; by_cases hi : i = d
                  · subst hi; have := congr_arg Fin.val (congr_fun hkm i); simp only [setCoord_self] at this; exact Fin.ext (by omega)
                  · have := congr_fun hkm i; simpa [setCoord, hi] using this
                · have := congr_fun heq_p m; simpa [Function.update_of_ne hm] using this
              have hc_eq : q₁.1.1 = q₂.1.1 := funext fun m => funext fun i => by
                have a1 := hx1 m i; have a2 := hx2 m i; rw [hx_eq] at a1
                exact Fin.ext ((Nat.div_eq_of_lt_le a1.1 a1.2).symm.trans (Nat.div_eq_of_lt_le a2.1 a2.2))
              exact Prod.ext (Sigma.ext hc_eq (heq_of_eq hx_eq)) ht_eq
            exact (Finset.card_image_of_injOn hinj).symm.le.trans ((Finset.card_le_card hsub).trans_eq (Finset.card_range s))
          exact_mod_cast hcard

private lemma coarse_dir_rem_sum {L G : Fin 3 → ℕ} {s p : ℕ} (hGs : ∀ i, G i * s ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) (_k : Fin p) (_d : Fin 3)
    (activeC : Finset (Fin p → GridPt G)) (stepC : (Fin p → GridPt G) → (Fin p → GridPt G))
    (hinj : Set.InjOn stepC ↑activeC) :
    ∑ c ∈ activeC,
      (rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)) +
       rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (stepC c j))) ≤
      2 * ∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)) := by
  have hEnn : ∀ c : Fin p → GridPt G, 0 ≤ rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)) :=
    fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeDiffSq_nonneg _ _ _ _
  rw [Finset.sum_add_distrib]
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ activeC) (fun c _ _ => hEnn c)
  have h2 : ∑ c ∈ activeC, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (stepC c j)) ≤
      ∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)) := by
    rw [← Finset.sum_image (f := fun c => rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j))) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hEnn c)
  linarith

/-- Single-step coarse energy bound across all `c : Fin p → GridPt G` for fixed `(k, d)`. -/
lemma coarse_dir_energy_le {L G : Fin 3 → ℕ} {s p : ℕ}
    (hp : 1 ≤ p) (hs_poinc : 20 * p * p ≤ s) (hs_good : 4 * p * p * (4 * p + 5) ^ 3 ≤ s)
    (hs_ray : 2 * (4 * p + 5) ^ 3 ≤ s) (hGs : ∀ i, G i * s ≤ L i)
    (f : (Fin p → Box3 L) → ℝ) (k : Fin p) (d : Fin 3) :
    let avgF (c : Fin p → GridPt G) : ℝ :=
      let Gd := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)
      (Gd.card : ℝ)⁻¹ * ∑ x ∈ Gd, f x
    let η_main : ℝ := (1 + 1 / (s : ℝ)) * (1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2))
    let η_rem : ℝ := (64 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2)
    (s : ℝ) ^ (3 * p) * ∑ c : Fin p → GridPt G,
        (avgF (Function.update c k (Function.update (c k) d (finNext (c k d)))) - avgF c) ^ 2 ≤
      η_main * (s : ℝ) ^ 2 * ∑ w : Fin p → Box3 L, edgeDiffSq f w k d +
        η_rem * (s : ℝ) ^ 2 *
          (∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j))) := by
  intro avgF η_main η_rem
  have hs_pos : 0 < s := by nlinarith
  have hs_r_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_ge_6p : 6 * p ≤ s := by
    have : 64 ≤ (4 * p + 5) ^ 3 := by
      have : 4 ≤ 4 * p + 5 := by omega
      calc 64 = 4 ^ 3 := by norm_num
        _ ≤ (4 * p + 5) ^ 3 := Nat.pow_le_pow_left this 3
    nlinarith
  have h1m_pos : 0 < 1 - 3 * (p : ℝ) / (s : ℝ) ^ 2 := by
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have : 3 * (p : ℝ) < (s : ℝ) := by exact_mod_cast (show 3 * p < s by omega)
    rw [sub_pos, div_lt_one (sq_pos_of_pos hs_r_pos)]; nlinarith
  let shift (x : Fin p → Box3 L) : Fin p → Box3 L :=
    if h : (x k d).val + s < L d then Function.update x k (setCoord (x k) d ((x k d).val + s) h) else x
  let ScleanOf (c : Fin p → GridPt G) : Finset (Fin p → Box3 L) :=
    ((Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)).filter fun x =>
      ∃ ht : (x k d).val + s < L d,
        let z' := setCoord (x k) d ((x k d).val + s) ht
        (∀ j, j ≠ k → 2 * (p + 1) < distInf z' (x j)) ∧
        (∀ j, j ≠ k → ∀ t : ℕ, t < s → ∀ ht' : (x k d).val + t < L d,
          setCoord (x k) d ((x k d).val + t) ht' ≠ x j)
  let activeC : Finset (Fin p → GridPt G) := Finset.univ.filter fun c => (c k d).val + 1 < G d
  let stepC (c : Fin p → GridPt G) : Fin p → GridPt G :=
    Function.update c k (Function.update (c k) d (finNext (c k d)))
  have hdrop : ∑ c : Fin p → GridPt G, (avgF (stepC c) - avgF c) ^ 2 =
      ∑ c ∈ activeC, (avgF (stepC c) - avgF c) ^ 2 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun c _ hnot => ?_
    have heq : finNext (c k d) = c k d := by
      have : ¬ (c k d).val + 1 < G d := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact Fin.ext (by simp only [finNext]; omega)
    have hsc : stepC c = c := by simp [stepC, heq]
    rw [hsc, sub_self, zero_pow (by norm_num)]
  have hbad_num : ∀ c ∈ activeC,
      let Gd := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)
      let Gd' := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p (stepC c))
      (Gd \ ScleanOf c).card ≤ 2 * p * s ^ (3 * p - 2) ∧
      (Gd' \ (ScleanOf c).image shift).card ≤ 2 * p * s ^ (3 * p - 2) := by
    intro c hc Gd Gd'
    have hlt : (c k d).val + 1 < G d := (Finset.mem_filter.mp hc).2
    have hfn : finNext (c k d) = ⟨(c k d).val + 1, hlt⟩ := Fin.ext (by simp only [finNext]; omega)
    have hstep_eq : stepC c = Function.update c k (Function.update (c k) d ⟨(c k d).val + 1, hlt⟩) := by
      simp [stepC, hfn]
    have hpow_s : s * s ^ (3 * (p - 1)) = s ^ (3 * p - 2) := by
      rw [show s * s ^ (3 * (p - 1)) = s ^ 1 * s ^ (3 * (p - 1)) by simp, ← pow_add]; congr 1; omega
    have hle_bd : p * (2 * (4 * p + 5) ^ 3 + s) * s ^ (3 * (p - 1)) ≤ 2 * p * s ^ (3 * p - 2) := by
      calc p * (2 * (4 * p + 5) ^ 3 + s) * s ^ (3 * (p - 1))
          ≤ p * (2 * s) * s ^ (3 * (p - 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p (by omega))
        _ = 2 * p * (s * s ^ (3 * (p - 1))) := by ring
        _ = 2 * p * s ^ (3 * p - 2) := by rw [hpow_s]
    have hf := card_step_bad_le hp hGs c k d hlt true
    have hb := card_step_bad_le hp hGs c k d hlt false
    simp only [↓reduceIte, Bool.false_eq_true] at hf hb
    have hb' : (Gd' \ (ScleanOf c).image shift).card ≤ p * (2 * (4 * p + 5) ^ 3 + s) * s ^ (3 * (p - 1)) := by
      have hGd'_eq : Gd' = (Finset.univ : Finset (Fin p → Box3 L)).filter
          (GoodCubeConf s p (Function.update c k (Function.update (c k) d ⟨(c k d).val + 1, hlt⟩))) := by
        rw [← hstep_eq]
      rw [hGd'_eq]; exact hb
    exact ⟨hf.trans hle_bd, hb'.trans hle_bd⟩
  have hclean_lb : ∀ c ∈ activeC,
      (s : ℝ) ^ (3 * p) * (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2) ≤ ((ScleanOf c).card : ℝ) ∧
      (s : ℝ) ^ (3 * p) / 2 ≤ ((ScleanOf c).card : ℝ) := by
    intro c hc
    let Gd := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)
    let Qp := Fintype.piFinset fun j : Fin p => coarseCube s hGs (c j)
    let Bad := Qp.filter fun x => ∃ j₁ j₂ : Fin p, j₁ ≠ j₂ ∧ distInf (x j₁) (x j₂) ≤ 2 * (p + 1)
    have hQ_card : Qp.card = s ^ (3 * p) := by
      rw [Fintype.card_piFinset]; simp_rw [coarseCube_card s hGs]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hbad_q : Bad.card ≤ p * s ^ (3 * p - 2) := by
      have h1 : Bad.card ≤ p * p * (4 * p + 5) ^ 3 * s ^ (3 * (p - 1)) := by
        simpa [show 2 * (2 * (p + 1)) + 1 = 4 * p + 5 by ring] using card_cube_bad_le s hGs p (2 * (p + 1)) c
      have h2 : p * p * (4 * p + 5) ^ 3 ≤ p * s := by nlinarith [hs_good]
      have hpow_s : s * s ^ (3 * (p - 1)) = s ^ (3 * p - 2) := by
        rw [show s * s ^ (3 * (p - 1)) = s ^ 1 * s ^ (3 * (p - 1)) by simp, ← pow_add]; congr 1; omega
      calc Bad.card ≤ p * s * s ^ (3 * (p - 1)) := h1.trans (Nat.mul_le_mul_right _ h2)
        _ = p * s ^ (3 * p - 2) := by rw [mul_assoc, hpow_s]
    have hsub_s : ScleanOf c ⊆ Gd := Finset.filter_subset _ _
    have hpart_q : Qp ⊆ Gd ∪ Bad := fun x hx => by
      by_cases hb : ∃ j₁ j₂ : Fin p, j₁ ≠ j₂ ∧ distInf (x j₁) (x j₂) ≤ 2 * (p + 1)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hb⟩)
      · push Not at hb
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx j)).2, hb⟩)
    have hGd_ge : s ^ (3 * p) ≤ Gd.card + Bad.card := by rw [← hQ_card]; exact (Finset.card_le_card hpart_q).trans (Finset.card_union_le _ _)
    have hGd_sd : Gd.card = (ScleanOf c).card + (Gd \ ScleanOf c).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub_s; omega
    have htot_le : s ^ (3 * p) ≤ (ScleanOf c).card + 3 * p * s ^ (3 * p - 2) := by
      have hb1 : (Gd \ ScleanOf c).card ≤ 2 * p * s ^ (3 * p - 2) := (hbad_num c hc).1
      have h3 : p * s ^ (3 * p - 2) + 2 * p * s ^ (3 * p - 2) = 3 * p * s ^ (3 * p - 2) := by ring
      omega
    have hpow_r : (s : ℝ) ^ (3 * p) = (s : ℝ) ^ 2 * (s : ℝ) ^ (3 * p - 2) := by
      rw [← pow_add]; congr 1; omega
    have htot_r : (s : ℝ) ^ (3 * p) ≤ ((ScleanOf c).card : ℝ) + 3 * (p : ℝ) * (s : ℝ) ^ (3 * p - 2) := by
      exact_mod_cast htot_le
    have h1 : (s : ℝ) ^ (3 * p) * (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2) ≤ ((ScleanOf c).card : ℝ) := by
      have hdiv : (s : ℝ) ^ (3 * p) * (3 * (p : ℝ) / (s : ℝ) ^ 2) = 3 * (p : ℝ) * (s : ℝ) ^ (3 * p - 2) := by
        rw [hpow_r]; field_simp [hs_r_pos.ne']
      linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - 3 * (p : ℝ) / (s : ℝ) ^ 2 := by
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      have : 6 * (p : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_6p
      rw [show (1 / 2 : ℝ) ≤ 1 - 3 * (p : ℝ) / (s : ℝ) ^ 2 ↔ 3 * (p : ℝ) / (s : ℝ) ^ 2 ≤ 1 / 2 by constructor <;> intro h <;> linarith,
          div_le_iff₀ (sq_pos_of_pos hs_r_pos)]; nlinarith
    exact ⟨h1, by nlinarith [h1, h2, pow_nonneg hs_r_pos.le (3 * p)]⟩
  have hcell : ∀ c ∈ activeC,
      let Gd := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p c)
      let Gd' := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p (stepC c))
      let Qp := Fintype.piFinset fun j : Fin p => coarseCube s hGs (c j)
      let Qp' := Fintype.piFinset fun j : Fin p => coarseCube s hGs (stepC c j)
      (s : ℝ) ^ (3 * p) * (avgF (stepC c) - avgF c) ^ 2 ≤
        η_main * (s : ℝ) *
          (∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
            if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0) +
        (32 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2) * (s : ℝ) ^ 2 *
          (rawEnergyOn f Qp + rawEnergyOn f Qp') := by
    intro c hc Gd Gd' Qp Qp'
    have hlt : (c k d).val + 1 < G d := (Finset.mem_filter.mp hc).2
    have hfn : finNext (c k d) = ⟨(c k d).val + 1, hlt⟩ := Fin.ext (by simp only [finNext]; omega)
    have hinj_sh : Set.InjOn shift ↑(ScleanOf c) := fun x₁ h1 x₂ h2 heq => by
      rcases (Finset.mem_filter.mp h1).2 with ⟨ht1, _, _⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨ht2, _, _⟩
      simp only [shift, dite_eq_left ht1, dite_eq_left ht2] at heq
      funext m; by_cases hm : m = k
      · subst hm; have hkm := congr_fun heq m; simp only [Function.update_self] at hkm
        funext i; by_cases hi : i = d
        · subst hi; have := congr_arg Fin.val (congr_fun hkm i); simp only [setCoord_self] at this; exact Fin.ext (by omega)
        · have := congr_fun hkm i; simpa [setCoord, hi] using this
      · have := congr_fun heq m; simpa [Function.update_of_ne hm] using this
    have himg_sub : (ScleanOf c).image shift ⊆ Gd' := fun x' hx' => by
      rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxG, ht, hz', _⟩
      have hG := (Finset.mem_filter.mp hxG).2
      simp only [shift, dite_eq_left ht]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m i => ?_, fun j₁ j₂ hne => ?_⟩
      · by_cases hm : m = k
        · subst hm; simp only [Function.update_self]
          by_cases hi : i = d
          · subst hi; rw [setCoord_self]; dsimp only
            have h1 := hG.1 m i
            have h2 : (stepC c m i).val = (c m i).val + 1 := by simp [stepC, hfn]
            rw [h2]; simp only [Nat.add_mul, one_mul] at h1 ⊢; omega
          · simp only [setCoord, Function.update_of_ne hi]
            simpa [stepC, Function.update_of_ne hi] using hG.1 m i
        · simp only [Function.update_of_ne hm]
          simpa [stepC, Function.update_of_ne hm] using hG.1 m i
      · by_cases h1 : j₁ = k
        · subst h1; simp only [Function.update_self, Function.update_of_ne (Ne.symm hne)]; exact hz' j₂ (Ne.symm hne)
        · by_cases h2 : j₂ = k
          · subst h2; simp only [Function.update_self, Function.update_of_ne h1]; rw [distInf_symm]; exact hz' j₁ h1
          · simp only [Function.update_of_ne h1, Function.update_of_ne h2]; exact hG.2 j₁ j₂ hne
    have hcard_sh : ((ScleanOf c).image shift).card = (ScleanOf c).card := Finset.card_image_of_injOn hinj_sh
    have hSc_sub : ScleanOf c ⊆ Gd := Finset.filter_subset _ _
    have hcl := hclean_lb c hc
    have hSc_pos : (0 : ℝ) < ((ScleanOf c).card : ℝ) := lt_of_lt_of_le (by positivity) hcl.2
    have hGd_pos : (0 : ℝ) < (Gd.card : ℝ) := lt_of_lt_of_le hSc_pos (by exact_mod_cast Finset.card_le_card hSc_sub)
    have hGd'_pos : (0 : ℝ) < (Gd'.card : ℝ) := lt_of_lt_of_le hSc_pos (by rw [← hcard_sh]; exact_mod_cast Finset.card_le_card himg_sub)
    let X : ℝ := ∑ x ∈ ScleanOf c, (f (shift x) - f x)
    let R1 : ℝ := ∑ x' ∈ Gd' \ (ScleanOf c).image shift, (f x' - avgF (stepC c))
    let R2 : ℝ := ∑ x ∈ Gd \ ScleanOf c, (f x - avgF c)
    have hident : ((ScleanOf c).card : ℝ) * (avgF (stepC c) - avgF c) = X + (R1 - R2) := by
      have hs1 : ∑ x ∈ ScleanOf c, f (shift x) = ∑ x' ∈ (ScleanOf c).image shift, f x' :=
        (Finset.sum_image hinj_sh).symm
      have hGd_sp : ∑ x ∈ Gd, f x = (∑ x ∈ Gd \ ScleanOf c, f x) + ∑ x ∈ ScleanOf c, f x :=
        (Finset.sum_sdiff hSc_sub).symm
      have hGd'_sp : ∑ x' ∈ Gd', f x' = (∑ x' ∈ Gd' \ (ScleanOf c).image shift, f x') + ∑ x' ∈ (ScleanOf c).image shift, f x' :=
        (Finset.sum_sdiff himg_sub).symm
      have hc1 : (Gd.card : ℝ) = ((Gd \ ScleanOf c).card : ℝ) + ((ScleanOf c).card : ℝ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card hSc_sub).symm
      have hc2 : (Gd'.card : ℝ) = ((Gd' \ (ScleanOf c).image shift).card : ℝ) + ((ScleanOf c).card : ℝ) := by
        rw [← hcard_sh]; exact_mod_cast (Finset.card_sdiff_add_card_eq_card himg_sub).symm
      have hM : (Gd.card : ℝ) * avgF c = ∑ x ∈ Gd, f x := by
        change (Gd.card : ℝ) * ((Gd.card : ℝ)⁻¹ * ∑ x ∈ Gd, f x) = ∑ x ∈ Gd, f x
        rw [← mul_assoc, mul_inv_cancel₀ hGd_pos.ne', one_mul]
      have hM' : (Gd'.card : ℝ) * avgF (stepC c) = ∑ x' ∈ Gd', f x' := by
        change (Gd'.card : ℝ) * ((Gd'.card : ℝ)⁻¹ * ∑ x' ∈ Gd', f x') = ∑ x' ∈ Gd', f x'
        rw [← mul_assoc, mul_inv_cancel₀ hGd'_pos.ne', one_mul]
      dsimp only [X, R1, R2]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hs1]
      rw [hc1] at hM; rw [hc2] at hM'
      linarith
    have hamgm : (X + (R1 - R2)) ^ 2 ≤ (1 + 1 / (s : ℝ)) * X ^ 2 + (1 + (s : ℝ)) * (R1 - R2) ^ 2 := by
      have hnn : 0 ≤ (X - (s : ℝ) * (R1 - R2)) ^ 2 := sq_nonneg _
      have heq : (1 + 1 / (s : ℝ)) * X ^ 2 + (1 + (s : ℝ)) * (R1 - R2) ^ 2 - (X + (R1 - R2)) ^ 2 =
          (X - (s : ℝ) * (R1 - R2)) ^ 2 / (s : ℝ) := by field_simp [hs_r_pos.ne']; ring
      linarith [div_nonneg hnn hs_r_pos.le]
    have hX_sq : X ^ 2 ≤ ((ScleanOf c).card : ℝ) * (s : ℝ) *
        ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
          if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0 := by
      have hcs1 : X ^ 2 ≤ ((ScleanOf c).card : ℝ) * ∑ x ∈ ScleanOf c, (f (shift x) - f x) ^ 2 := by
        simpa [X] using sq_sum_le_card_mul_sum_sq (s := ScleanOf c) (f := fun x => f (shift x) - f x)
      have hline : ∀ x ∈ ScleanOf c, (f (shift x) - f x) ^ 2 ≤ (s : ℝ) *
          ∑ t ∈ Finset.range s,
            if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0 := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxG, ht, hz', hfree⟩
        have hG := (Finset.mem_filter.mp hxG).2
        have hother : ∀ j₁ j₂, j₁ ≠ k → j₂ ≠ k → x j₁ = x j₂ → j₁ = j₂ := fun j₁ j₂ h1 h2 he => by
          by_contra hne; have := hG.2 j₁ j₂ hne; rw [he, distInf_self] at this; omega
        have hld := line_diff_sq_le_sum f x k d hother (x k) (x k d).isLt ht
          (fun t ht_bd h1 h2 j hj heq => by
            have hmin : min (x k d).val ((x k d).val + s) = (x k d).val := Nat.min_eq_left (Nat.le_add_right _ _)
            have hmax : max (x k d).val ((x k d).val + s) = (x k d).val + s := Nat.max_eq_right (Nat.le_add_right _ _)
            rw [hmin] at h1; rw [hmax] at h2
            by_cases hlt_s : t < (x k d).val + s
            · have ht' : (x k d).val + (t - (x k d).val) < L d := by omega
              apply hfree j hj (t - (x k d).val) (by omega) ht'
              refine Eq.trans ?_ heq.symm
              funext i; by_cases hi : i = d
              · subst hi; simp only [setCoord_self]; exact Fin.ext (by dsimp; omega)
              · simp [setCoord, hi]
            · have hteq : t = (x k d).val + s := by omega
              have heq' : setCoord (x k) d ((x k d).val + s) ht = x j := by
                refine Eq.trans ?_ heq.symm
                funext i; by_cases hi : i = d
                · subst hi; simp only [setCoord_self]; exact Fin.ext (by dsimp; omega)
                · simp [setCoord, hi]
              have := hz' j hj; rw [heq', distInf_self] at this; omega)
        have hnd : natDist (x k d).val ((x k d).val + s) = s := by unfold natDist; omega
        have hmin : min (x k d).val ((x k d).val + s) = (x k d).val := Nat.min_eq_left (Nat.le_add_right _ _)
        have hmax : max (x k d).val ((x k d).val + s) = (x k d).val + s := Nat.max_eq_right (Nat.le_add_right _ _)
        have hself : Function.update x k (setCoord (x k) d (x k d).val (x k d).isLt) = x := by
          funext m; by_cases hm : m = k
          · subst hm; simp [setCoord]
          · simp [Function.update_of_ne hm]
        rw [hnd, hmin, hmax, hself, show Function.update x k (setCoord (x k) d ((x k d).val + s) ht) = shift x by
          simp [shift, dite_eq_left ht]] at hld
        refine hld.trans_eq ?_; congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun t _ => t.val - (x k d).val)
          (fun t ht' => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht').2; omega))
          (fun t₁ h1 t₂ h2 heq => Fin.ext (by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
          (fun u hu => ⟨⟨(x k d).val + u, by have := Finset.mem_range.mp hu; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hu; omega⟩, by dsimp; omega⟩)
          (fun t ht' => by
            have hb' := (Finset.mem_filter.mp ht').2
            have htd : (x k d).val + (t.val - (x k d).val) < L d := by omega
            rw [dite_eq_left htd]
            have hupd : Function.update (x k) d t = setCoord (x k) d ((x k d).val + (t.val - (x k d).val)) htd := by
              funext i; by_cases hi : i = d
              · subst hi; rw [Function.update_self, setCoord_self]; exact Fin.ext (by dsimp; omega)
              · rw [Function.update_of_ne hi, setCoord, Function.update_of_ne hi]
            rw [hupd])
      calc X ^ 2 ≤ ((ScleanOf c).card : ℝ) * ∑ x ∈ ScleanOf c, (f (shift x) - f x) ^ 2 := hcs1
        _ ≤ ((ScleanOf c).card : ℝ) * ∑ x ∈ ScleanOf c, (s : ℝ) *
              ∑ t ∈ Finset.range s, if ht : (x k d).val + t < L d then
                edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hline) hSc_pos.le
        _ = _ := by rw [← Finset.mul_sum, mul_assoc]
    have hvar_bd : ∀ (d0 : Fin p → GridPt G),
        let Gd0 := (Finset.univ : Finset (Fin p → Box3 L)).filter (GoodCubeConf s p d0)
        let Qp0 := Fintype.piFinset fun j : Fin p => coarseCube s hGs (d0 j)
        ∑ x ∈ Gd0, (f x - avgF d0) ^ 2 ≤ 1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * rawEnergyOn f Qp0 :=
      fun d0 => cube_var_bd hp hs_poinc hs_good hGs d0 f
    have hrem_bd : (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (1 + (s : ℝ)) * (R1 - R2) ^ 2 ≤
        (32 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2) * (s : ℝ) ^ 2 *
          (rawEnergyOn f Qp + rawEnergyOn f Qp') := by
      have hR1_sq : R1 ^ 2 ≤ 2 * (p : ℝ) * (s : ℝ) ^ (3 * p - 2) *
          (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * rawEnergyOn f Qp') := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Gd' \ (ScleanOf c).image shift) (f := fun x' => f x' - avgF (stepC c))
        have hsub_s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := Gd') (t := (ScleanOf c).image shift))
          (fun x' _ _ => sq_nonneg (f x' - avgF (stepC c)))
        have hcn : ((Gd' \ (ScleanOf c).image shift).card : ℝ) ≤ 2 * (p : ℝ) * (s : ℝ) ^ (3 * p - 2) := by
          exact_mod_cast (hbad_num c hc).2
        exact hcs.trans (mul_le_mul hcn (hsub_s.trans (hvar_bd (stepC c))) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hR2_sq : R2 ^ 2 ≤ 2 * (p : ℝ) * (s : ℝ) ^ (3 * p - 2) *
          (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * rawEnergyOn f Qp) := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Gd \ ScleanOf c) (f := fun x => f x - avgF c)
        have hsub_s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := Gd) (t := ScleanOf c))
          (fun x _ _ => sq_nonneg (f x - avgF c))
        have hcn : ((Gd \ ScleanOf c).card : ℝ) ≤ 2 * (p : ℝ) * (s : ℝ) ^ (3 * p - 2) := by
          exact_mod_cast (hbad_num c hc).1
        exact hcs.trans (mul_le_mul hcn (hsub_s.trans (hvar_bd c)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hR_tot : (R1 - R2) ^ 2 ≤ 2 * R1 ^ 2 + 2 * R2 ^ 2 := by nlinarith [sq_nonneg (R1 + R2)]
      have hfac_le : (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 ≤ 4 / (s : ℝ) ^ (3 * p) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hSc_pos) (by positivity)]
        have h2 := mul_le_mul hcl.2 hcl.2 (by positivity) (by positivity)
        have h4 : (s : ℝ) ^ (3 * p) * (s : ℝ) ^ (3 * p) ≤ 4 * ((ScleanOf c).card * (ScleanOf c).card) := by linarith
        simpa [sq] using h4
      have h1s : 1 + (s : ℝ) ≤ 2 * (s : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        linarith
      have hpow_r : (s : ℝ) ^ (3 * p) = (s : ℝ) ^ 2 * (s : ℝ) ^ (3 * p - 2) := by rw [← pow_add]; congr 1; omega
      calc (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (1 + (s : ℝ)) * (R1 - R2) ^ 2
          ≤ (4 / (s : ℝ) ^ (3 * p)) * (2 * (s : ℝ)) *
              (2 * (2 * (p : ℝ) * (s : ℝ) ^ (3 * p - 2) *
                (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2 * (s : ℝ) ^ 2 * (rawEnergyOn f Qp + rawEnergyOn f Qp')))) := by
              refine mul_le_mul (mul_le_mul hfac_le h1s (by positivity) (by positivity)) (by linarith) (sq_nonneg _) (by positivity)
        _ = (32 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2) * (s : ℝ) ^ 2 *
              (rawEnergyOn f Qp + rawEnergyOn f Qp') := by
              rw [hpow_r]; field_simp [hs_r_pos.ne']; ring
    have hmain_bd : (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (1 + 1 / (s : ℝ)) * X ^ 2 ≤
        η_main * (s : ℝ) *
          ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
            if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0 := by
      have hratio : (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ≤ 1 / (1 - 3 * (p : ℝ) / (s : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hSc_pos h1m_pos]; linarith [hcl.1]
      have hsum_nn : 0 ≤ ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
          if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact edgeDiffSq_nonneg _ _ _ _; exact le_rfl]
      have hT_eq : (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (1 + 1 / (s : ℝ)) *
          (((ScleanOf c).card : ℝ) * (s : ℝ) *
            ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
              if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0) =
          (1 + 1 / (s : ℝ)) * ((s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ)) * (s : ℝ) *
            ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
              if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0 := by
        have hne : ((ScleanOf c).card : ℝ) ≠ 0 := hSc_pos.ne'
        generalize ((ScleanOf c).card : ℝ) = M at hne ⊢
        generalize (∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
          if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0) = T
        field_simp [hne]
      calc (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (1 + 1 / (s : ℝ)) * X ^ 2
          ≤ _ := mul_le_mul_of_nonneg_left hX_sq (by positivity)
        _ = _ := hT_eq
        _ ≤ η_main * (s : ℝ) * _ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hs_r_pos.le) hsum_nn
    have hsq_eq : (avgF (stepC c) - avgF c) ^ 2 = ((ScleanOf c).card : ℝ)⁻¹ ^ 2 * (X + (R1 - R2)) ^ 2 := by
      rw [← hident, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hSc_pos.ne', one_pow, one_mul]
    rw [hsq_eq]
    calc (s : ℝ) ^ (3 * p) * (((ScleanOf c).card : ℝ)⁻¹ ^ 2 * (X + (R1 - R2)) ^ 2)
        ≤ (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * ((1 + 1 / (s : ℝ)) * X ^ 2 + (1 + (s : ℝ)) * (R1 - R2) ^ 2) := by
            rw [show (s : ℝ) ^ (3 * p) * (((ScleanOf c).card : ℝ)⁻¹ ^ 2 * (X + (R1 - R2)) ^ 2) =
              (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (X + (R1 - R2)) ^ 2 by rw [div_eq_mul_inv, inv_pow]; ring]
            exact mul_le_mul_of_nonneg_left hamgm (div_nonneg (pow_nonneg hs_r_pos.le _) (sq_nonneg _))
      _ = (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (1 + 1 / (s : ℝ)) * X ^ 2 +
          (s : ℝ) ^ (3 * p) / ((ScleanOf c).card : ℝ) ^ 2 * (1 + (s : ℝ)) * (R1 - R2) ^ 2 := by ring
      _ ≤ _ := add_le_add hmain_bd hrem_bd
  rw [hdrop, Finset.mul_sum]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmain_sum : ∑ c ∈ activeC, ∑ x ∈ ScleanOf c, ∑ t ∈ Finset.range s,
      (if ht : (x k d).val + t < L d then edgeDiffSq f (Function.update x k (setCoord (x k) d ((x k d).val + t) ht)) k d else 0) ≤
      (s : ℝ) * ∑ w : Fin p → Box3 L, edgeDiffSq f w k d := by
    exact coarse_dir_main_sum hGs f k d activeC ScleanOf (fun c x hx => (Finset.mem_filter.mp hx).1) (fun c x hx => (Finset.mem_filter.mp hx).2.choose)
  have hrem_sum : ∑ c ∈ activeC,
      (rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)) +
       rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (stepC c j))) ≤
      2 * ∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun j => coarseCube s hGs (c j)) :=
    coarse_dir_rem_sum hGs f k d activeC stepC (fun c₁ h1 c₂ h2 heq => by
      have hlt1 := (Finset.mem_filter.mp h1).2; have hlt2 := (Finset.mem_filter.mp h2).2
      have hfn1 : finNext (c₁ k d) = ⟨(c₁ k d).val + 1, hlt1⟩ := Fin.ext (by simp only [finNext]; omega)
      have hfn2 : finNext (c₂ k d) = ⟨(c₂ k d).val + 1, hlt2⟩ := Fin.ext (by simp only [finNext]; omega)
      funext m; by_cases hm : m = k
      · subst hm; have hkm := congr_fun heq m; simp only [stepC, Function.update_self, hfn1, hfn2] at hkm
        funext i; by_cases hi : i = d
        · subst hi; have := congr_arg Fin.val (congr_fun hkm i); simp only [Function.update_self] at this; exact Fin.ext (by omega)
        · have := congr_fun hkm i; simpa [Function.update_of_ne hi] using this
      · have := congr_fun heq m; simpa [stepC, Function.update_of_ne hm] using this)
  have hηm_nn : 0 ≤ η_main := mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hs_r_pos.le)) (div_nonneg zero_le_one h1m_pos.le)
  have hηr_nn : 0 ≤ (32 * (p : ℝ) / (s : ℝ)) * (1600 * (p : ℝ) * ((p : ℝ) + 1) ^ 2) * (s : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hs_r_pos.le)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))) (sq_nonneg _)
  refine add_le_add
    ((mul_le_mul_of_nonneg_left hmain_sum (mul_nonneg hηm_nn hs_r_pos.le)).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_left hrem_sum hηr_nn).trans_eq (by dsimp only [η_rem]; ring))

/-- Exact disjointness: `∑_c rawEnergyOn f (Q_p c) ≤ rawEnergyP f`! -/
lemma sum_rawEnergyOn_coarseCube_le {L G : Fin 3 → ℕ} {s p : ℕ}
    (hGs : ∀ i, G i * s ≤ L i) (f : (Fin p → Box3 L) → ℝ) :
    ∑ c : Fin p → GridPt G, rawEnergyOn f (Fintype.piFinset fun k => coarseCube s hGs (c k)) ≤ rawEnergyP f := by
  have hdj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p → GridPt G)) : Set (Fin p → GridPt G))
      (fun c => Fintype.piFinset fun k => coarseCube s hGs (c k)) := fun c₁ _ c₂ _ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
    apply hne; funext k; funext i
    have a1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h1 k)).2 i
    have a2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h2 k)).2 i
    exact Fin.ext (by
      have h1d : (x k i).val / s = (c₁ k i).val := Nat.div_eq_of_lt_le a1.1 a1.2
      have h2d : (x k i).val / s = (c₂ k i).val := Nat.div_eq_of_lt_le a2.1 a2.2
      omega)
  dsimp only [rawEnergyOn, rawEnergyP]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.sum_biUnion hdj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => edgeDiffSq_nonneg _ _ _ _

end Conjectures.EdgePublic.FerroThermalPressureLimits

