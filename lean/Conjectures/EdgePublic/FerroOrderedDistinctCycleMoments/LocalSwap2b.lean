import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.LocalSwap2

/-
Local reconnection theorem (Z10).
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section LocalSwapZ10b

private lemma z10_nb_two {l r : ℕ} {β t : ℝ} (_ht_pos : 0 < t)
    (z₁ z₂ : Tor l) (hdisj : Disjoint (boxSet l r z₁) (boxSet l r z₂))
    (H : Perm (Tor l) → Perm (Tor l) → ℝ) :
    z10_Eω l β t (fun π₀ _ e => if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then H π₀ (net e) else 0) =
    (tot l β (wt 0))⁻¹ * ∑ π₀, edgeWt l univ (β - t) π₀ * ∑ σ₁, ∑ σ₂, ∑ σ₃,
      edgeWt l (intEdges l r z₁) t σ₁ * edgeWt l (intEdges l r z₂) t σ₂ *
      edgeWt l (univ.filter fun e => e.1 ∉ boxSet l r z₁ ∪ boxSet l r z₂ ∧ tip e ∉ boxSet l r z₁ ∪ boxSet l r z₂) t σ₃ *
      H π₀ (σ₁.trans (σ₂.trans σ₃)) * (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) := by
  set B₁ := boxSet l r z₁; set B₂ := boxSet l r z₂
  set E₁ := intEdges l r z₁; set E₂ := intEdges l r z₂
  set E₃ : Finset (Edge l) := univ.filter fun e => e.1 ∉ B₁ ∪ B₂ ∧ tip e ∉ B₁ ∪ B₂
  have hd12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 =>
    Finset.disjoint_left.mp hdisj (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  have hd12_3 : Disjoint (E₁ ∪ E₂) E₃ := Finset.disjoint_left.mpr fun e h1 h3 => by
    have h3' := (mem_filter.mp h3).2.1
    rcases mem_union.mp h1 with h | h
    · exact h3' (mem_union_left _ (mem_filter.mp h).2.1)
    · exact h3' (mem_union_right _ (mem_filter.mp h).2.1)
  have hnb_set : ∀ e : Edge l,
      (e ∉ bdryEdges l r z₁ ∧ e ∉ bdryEdges l r z₂) ↔ e ∈ (E₁ ∪ E₂) ∪ E₃ := fun e => by
    simp only [bdryEdges, intEdges, extEdges, E₁, E₂, E₃, B₁, B₂, Finset.mem_sdiff, mem_univ,
      true_and, not_not, mem_union, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · exact Or.inl (Or.inl ⟨ha1, hb1⟩)
      · rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact Or.inl (Or.inr ⟨ha2, hb2⟩)
        · exact Or.inr ⟨by tauto, by tauto⟩
    · rintro ((⟨ha1, hb1⟩ | ⟨ha2, hb2⟩) | ⟨ha3, hb3⟩)
      · refine ⟨Or.inl ⟨ha1, hb1⟩, Or.inr ⟨Finset.disjoint_left.mp hdisj ha1, Finset.disjoint_left.mp hdisj hb1⟩⟩
      · refine ⟨Or.inr ⟨Finset.disjoint_right.mp hdisj ha2, Finset.disjoint_right.mp hdisj hb2⟩, Or.inl ⟨ha2, hb2⟩⟩
      · exact ⟨Or.inr ⟨by tauto, by tauto⟩, Or.inr ⟨by tauto, by tauto⟩⟩
  have hc12 : ∀ a ∈ E₁, ∀ b ∈ E₂, Commute (edgeSwap a) (edgeSwap b) := fun _ ha _ hb =>
    z10_comm_ie z₁ ha (mem_filter.mpr ⟨mem_univ _,
      Finset.disjoint_right.mp hdisj (mem_filter.mp hb).2.1,
      Finset.disjoint_right.mp hdisj (mem_filter.mp hb).2.2⟩)
  have hc12_3 : ∀ a ∈ E₁ ∪ E₂, ∀ b ∈ E₃, Commute (edgeSwap a) (edgeSwap b) := fun _ ha _ hb => by
    have hb' := (mem_filter.mp hb).2
    rcases mem_union.mp ha with h1 | h2
    · exact z10_comm_ie z₁ h1 (mem_filter.mpr ⟨mem_univ _, fun hm => hb'.1 (mem_union_left _ hm),
        fun hm => hb'.2 (mem_union_left _ hm)⟩)
    · exact z10_comm_ie z₂ h2 (mem_filter.mpr ⟨mem_univ _, fun hm => hb'.1 (mem_union_right _ hm),
        fun hm => hb'.2 (mem_union_right _ hm)⟩)
  dsimp only [z10_Eω]; congr 1; refine Finset.sum_congr rfl fun π₀ _ => congrArg _ ?_
  have hnb_sum : ∀ n, ∑ e : Fin n → Edge l,
      (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then H π₀ (net e) else 0) *
      (2 : ℝ) ^ numCyc ((net e).trans π₀) =
      ∑ τ : Perm (Tor l), (∑ e : Fin n → ↑((E₁ ∪ E₂) ∪ E₃), if net (fun i => (e i).1) = τ then (1 : ℝ) else 0) *
        (H π₀ τ * (2 : ℝ) ^ numCyc (τ.trans π₀)) := fun n => by
    trans ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∀ i, e i ∈ (E₁ ∪ E₂) ∪ E₃),
        H π₀ (net e) * (2 : ℝ) ^ numCyc ((net e).trans π₀)
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => by
        have : ((∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂)) ↔
            ∀ i, e i ∈ (E₁ ∪ E₂) ∪ E₃ := by simp_rw [← hnb_set]; exact forall_and.symm
        by_cases hc : ∀ i, e i ∈ (E₁ ∪ E₂) ∪ E₃ <;> simp [this]
    · have hbij : (∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∀ i, e i ∈ (E₁ ∪ E₂) ∪ E₃),
          H π₀ (net e) * (2 : ℝ) ^ numCyc ((net e).trans π₀)) =
          ∑ e' : Fin n → ↑((E₁ ∪ E₂) ∪ E₃),
            H π₀ (net (fun i => (e' i).1)) * (2 : ℝ) ^ numCyc ((net (fun i => (e' i).1)).trans π₀) :=
        Finset.sum_bij (fun e he => fun i => (⟨e i, (mem_filter.mp he).2 i⟩ : ↑((E₁ ∪ E₂) ∪ E₃)))
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
          (fun e' _ => ⟨fun i => (e' i).1, mem_filter.mpr ⟨mem_univ _, fun i => (e' i).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e' _ => by
        rw [Finset.sum_eq_single (net (fun i => (e' i).1)) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
        simp
  simp_rw [hnb_sum]
  calc ∑' n, (t / 2) ^ n / (n.factorial : ℝ) * ∑ τ, _
      = ∑ τ, edgeWt l ((E₁ ∪ E₂) ∪ E₃) t τ * (H π₀ τ * (2 : ℝ) ^ numCyc (τ.trans π₀)) := by
        simp_rw [edgeWt, ← tsum_mul_right]
        rw [← Summable.tsum_finsetSum fun τ _ => (edgeWt_summable l _ t τ).mul_right _]
        exact tsum_congr fun n => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp_rw [edgeWt_union_comm hd12_3 hc12_3 t]
        trans ∑ σ₁₂, ∑ σ₃, edgeWt l (E₁ ∪ E₂) t σ₁₂ * edgeWt l E₃ t σ₃ *
            (H π₀ (σ₁₂.trans σ₃) * (2 : ℝ) ^ numCyc ((σ₁₂.trans σ₃).trans π₀))
        · trans ∑ τ, ∑ σ₁₂, ∑ σ₃,
              (if σ₁₂.trans σ₃ = τ then edgeWt l (E₁ ∪ E₂) t σ₁₂ * edgeWt l E₃ t σ₃ else 0) *
                (H π₀ τ * (2 : ℝ) ^ numCyc (τ.trans π₀))
          · refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ₁₂ _ => Finset.sum_mul _ _ _
          · conv_lhs => arg 2; ext τ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; conv_lhs => arg 2; ext σ₃; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ₁₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
            rw [Finset.sum_eq_single (σ₁₂.trans σ₃) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
            simp
        · simp_rw [edgeWt_union_comm hd12 hc12 t]
          trans ∑ σ₁₂, ∑ σ₃, ∑ σ₁, ∑ σ₂,
              (if σ₁.trans σ₂ = σ₁₂ then edgeWt l E₁ t σ₁ * edgeWt l E₂ t σ₂ else 0) *
                (edgeWt l E₃ t σ₃ * (H π₀ (σ₁₂.trans σ₃) * (2 : ℝ) ^ numCyc ((σ₁₂.trans σ₃).trans π₀)))
          · refine Finset.sum_congr rfl fun σ₁₂ _ => Finset.sum_congr rfl fun σ₃ _ => ?_
            rw [mul_assoc, Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ₁ _ => Finset.sum_mul _ _ _
          · conv_lhs => arg 2; ext σ₁₂; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext σ₁; arg 2; ext σ₁₂; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext σ₁; arg 2; ext σ₂; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
              Finset.sum_congr rfl fun σ₃ _ => ?_
            rw [Finset.sum_eq_single (σ₁.trans σ₂) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
            simp [show (σ₁.trans σ₂).trans σ₃ = σ₁.trans (σ₂.trans σ₃) from rfl]; ring

private lemma z10_cov_two_inner {l r k : ℕ} {t : ℝ} (ht_pos : 0 < t)
    (z₁ z₂ : Tor l) (hdisj : Disjoint (boxSet l r z₁) (boxSet l r z₂))
    (hint_pos1 : ∀ σ : Perm (Tor l), (∀ x, x ∉ boxSet l r z₁ → σ x = x) → 0 < edgeWt l (intEdges l r z₁) t σ)
    (hint_pos2 : ∀ σ : Perm (Tor l), (∀ x, x ∉ boxSet l r z₂ → σ x = x) → 0 < edgeWt l (intEdges l r z₂) t σ)
    (π₀ : Perm (Tor l)) :
    let B₁ := boxSet l r z₁
    let B₂ := boxSet l r z₂
    let E₃ : Finset (Edge l) := univ.filter fun e => e.1 ∉ B₁ ∪ B₂ ∧ tip e ∉ B₁ ∪ B₂
    (∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l), ∑ σ₃ : Perm (Tor l),
      edgeWt l (intEdges l r z₁) t σ₁ * edgeWt l (intEdges l r z₂) t σ₂ * edgeWt l E₃ t σ₃ *
      (((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
       ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
         (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
           edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (σ₁.trans (σ₂.trans σ₃)) * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) /
             edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (σ₁.trans (σ₂.trans σ₃))) *
           (edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (σ₁.trans (σ₂.trans σ₃)) * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) /
             edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (σ₁.trans (σ₂.trans σ₃))))) *
      (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀)) =
    ∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l), ∑ σ₃ : Perm (Tor l),
      edgeWt l (intEdges l r z₁) t σ₁ * edgeWt l (intEdges l r z₂) t σ₂ * edgeWt l E₃ t σ₃ *
      (((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
        ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
          (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
            (2 : ℝ) ^ ((numCyc (((σ₁.trans (σ₂.trans σ₃)).trans π₀) *
              embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ *
              embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
              (numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) : ℤ))) *
      (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) := by
  intro B₁ B₂ E₃
  have hsupp3 : ∀ σ₃, 0 < edgeWt l E₃ t σ₃ → (∀ x ∈ B₁, σ₃ x = x) ∧ (∀ x ∈ B₂, σ₃ x = x) := by
    intro σ₃ hp
    have hfix : ∀ x, x ∈ B₁ ∪ B₂ → σ₃ x = x := fun x hx => by
      by_contra hne
      have h0 : edgeWt l E₃ t σ₃ = 0 := by
        unfold edgeWt; refine (tsum_congr fun n => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e _ =>
          ite_eq_right fun he => ?_)).trans tsum_zero
        have hf : ∀ (m : ℕ) (f : Fin m → E₃), net (fun i => (f i).1) x = x := fun m => by
          induction m with
          | zero => intro _; simp [net]
          | succ m ihm =>
            intro f; rw [show (fun i => (f i).1) = Fin.snoc (Fin.init (fun i => (f i).1)) (f (Fin.last m)).1 from
              (Fin.snoc_init_self _).symm, net_snoc, Equiv.trans_apply,
              show Fin.init (fun i => (f i).1) = fun i => (f i.castSucc).1 from rfl,
              ihm (fun i => f i.castSucc)]
            have hm := (mem_filter.mp (f (Fin.last m)).2).2
            exact Equiv.swap_apply_of_ne_of_ne (fun h => hm.1 (h ▸ hx)) (fun h => hm.2 (h ▸ hx))
        exact hne (he ▸ hf n e)
      linarith
    exact ⟨fun x hx => hfix x (mem_union_left _ hx), fun x hx => hfix x (mem_union_right _ hx)⟩
  have hcancel : ∀ σ₁ σ₂ σ₃,
      edgeWt l (intEdges l r z₁) t σ₁ * edgeWt l (intEdges l r z₂) t σ₂ * edgeWt l E₃ t σ₃ *
      (((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
       ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
         (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁, ∑ τ₂,
           edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (σ₁.trans (σ₂.trans σ₃)) * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) /
             edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (σ₁.trans (σ₂.trans σ₃))) *
           (edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (σ₁.trans (σ₂.trans σ₃)) * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) /
             edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (σ₁.trans (σ₂.trans σ₃))))) *
      (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) =
      ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
      ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach, ∑ τ₁, ∑ τ₂,
        edgeWt l E₃ t σ₃ * edgeWt l (intEdges l r z₁) t (σ₁ * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) *
        edgeWt l (intEdges l r z₂) t (σ₂ * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) *
        (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) := by
    intro σ₁ σ₂ σ₃
    by_cases h3 : edgeWt l E₃ t σ₃ = 0; · simp [h3]
    by_cases hs1 : ∀ x, x ∉ B₁ → σ₁ x = x
    · by_cases hs2 : ∀ x, x ∉ B₂ → σ₂ x = x
      · have h1 : edgeWt l (intEdges l r z₁) t σ₁ ≠ 0 := (hint_pos1 σ₁ hs1).ne'
        have h2 : edgeWt l (intEdges l r z₂) t σ₂ ≠ 0 := (hint_pos2 σ₂ hs2).ne'
        have ⟨hs31, hs32⟩ := hsupp3 σ₃ (lt_of_le_of_ne (edgeWt_nonneg _ ht_pos.le _) (Ne.symm h3))
        obtain ⟨hr1', hr2'⟩ := z10_restrictBox_two z₁ z₂ σ₁ σ₂ σ₃ hdisj hs1 hs2 hs31 hs32
        rw [hr1', hr2']; simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
      · push Not at hs2; obtain ⟨x, hx, hne⟩ := hs2
        have h2 : edgeWt l (intEdges l r z₂) t σ₂ = 0 := by
          by_contra hn
          exact hne (z10_supp_int z₂ σ₂ (lt_of_le_of_ne (edgeWt_nonneg (intEdges l r z₂) ht_pos.le σ₂) (Ne.symm hn)) x hx)
        rw [h2]; simp only [mul_zero, zero_mul]
        symm
        exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun f₂ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun τ₂ _ => by
            have hρx : (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹ x = x := by
              have hfx : embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂ x = x :=
                embPerm_apply_notMem (z10_fInj f₂) τ₂ (fun i he => hx (he ▸ (f₂.1 i).2))
              exact (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂).symm_apply_eq.mpr hfx.symm
            have h2' : edgeWt l (intEdges l r z₂) t (σ₂ * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) = 0 := by
              by_contra hn
              have hfx := z10_supp_int z₂ _ (lt_of_le_of_ne (edgeWt_nonneg (intEdges l r z₂) ht_pos.le _) (Ne.symm hn)) x hx
              simp only [Perm.mul_apply, hρx] at hfx; exact hne hfx
            simp [h2'])
    · push Not at hs1; obtain ⟨x, hx, hne⟩ := hs1
      have h1 : edgeWt l (intEdges l r z₁) t σ₁ = 0 := by
        by_contra hn
        exact hne (z10_supp_int z₁ σ₁ (lt_of_le_of_ne (edgeWt_nonneg (intEdges l r z₁) ht_pos.le σ₁) (Ne.symm hn)) x hx)
      rw [h1]; simp only [zero_mul]
      symm
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f₁ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun τ₁ _ => Finset.sum_eq_zero fun _ _ => by
          have hρx : (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹ x = x := by
            have hfx : embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ x = x :=
              embPerm_apply_notMem (z10_fInj f₁) τ₁ (fun i he => hx (he ▸ (f₁.1 i).2))
            exact (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁).symm_apply_eq.mpr hfx.symm
          have h1' : edgeWt l (intEdges l r z₁) t (σ₁ * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) = 0 := by
            by_contra hn
            have hfx := z10_supp_int z₁ _ (lt_of_le_of_ne (edgeWt_nonneg (intEdges l r z₁) ht_pos.le _) (Ne.symm hn)) x hx
            simp only [Perm.mul_apply, hρx] at hfx; exact hne hfx
          simp [h1'])
  have hreind2 : ∀ (f₁ : {g // g ∈ injTuples k B₁}) (f₂ : {g // g ∈ injTuples k B₂})
      (τ₁ τ₂ : Perm (Fin k)) (σ₃ : Perm (Tor l)),
      ∑ σ₁, ∑ σ₂, edgeWt l E₃ t σ₃ *
        edgeWt l (intEdges l r z₁) t (σ₁ * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) *
        edgeWt l (intEdges l r z₂) t (σ₂ * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) *
        (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) =
      ∑ σ₁', ∑ σ₂', edgeWt l E₃ t σ₃ * edgeWt l (intEdges l r z₁) t σ₁' * edgeWt l (intEdges l r z₂) t σ₂' *
        (2 : ℝ) ^ numCyc (((σ₁'.trans (σ₂'.trans σ₃)).trans π₀) *
          embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ * embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) := by
    intro f₁ f₂ τ₁ τ₂ σ₃
    set ρ₁ := embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁
    set ρ₂ := embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂
    let bij1 : Perm (Tor l) ≃ Perm (Tor l) :=
      { toFun := fun σ₁' => σ₁' * ρ₁, invFun := fun σ₁ => σ₁ * ρ₁⁻¹
        left_inv := fun _ => by group, right_inv := fun _ => by group }
    let bij2 : Perm (Tor l) ≃ Perm (Tor l) :=
      { toFun := fun σ₂' => σ₂' * ρ₂, invFun := fun σ₂ => σ₂ * ρ₂⁻¹
        left_inv := fun _ => by group, right_inv := fun _ => by group }
    rw [← bij1.sum_comp]
    refine Finset.sum_congr rfl fun σ₁' _ => ?_
    rw [← bij2.sum_comp]
    refine Finset.sum_congr rfl fun σ₂' _ => ?_
    change edgeWt l E₃ t σ₃ * edgeWt l (intEdges l r z₁) t ((σ₁' * ρ₁) * ρ₁⁻¹) *
      edgeWt l (intEdges l r z₂) t ((σ₂' * ρ₂) * ρ₂⁻¹) *
      (2 : ℝ) ^ numCyc (((σ₁' * ρ₁).trans ((σ₂' * ρ₂).trans σ₃)).trans π₀) = _
    by_cases h1 : edgeWt l (intEdges l r z₁) t σ₁' = 0; · simp [h1]
    by_cases h2 : edgeWt l (intEdges l r z₂) t σ₂' = 0; · simp [h2]
    have h1_fix : ∀ x, x ∉ B₁ → σ₁' x = x := z10_supp_int z₁ σ₁' (lt_of_le_of_ne (edgeWt_nonneg (intEdges l r z₁) ht_pos.le σ₁') (Ne.symm h1))
    have hρ2_fix1 : ∀ x ∈ B₁, ρ₂ x = x := fun x hx =>
      embPerm_apply_notMem (z10_fInj f₂) τ₂ (fun i he => Finset.disjoint_left.mp hdisj hx (he ▸ (f₂.1 i).2))
    have hρ2_comm_σ1 : ρ₂ * σ₁' = σ₁' * ρ₂ := by
      apply Equiv.ext; intro x; simp only [Perm.mul_apply]
      by_cases hx : x ∈ B₁
      · have hsx : σ₁' x ∈ B₁ := by
          by_contra hn
          have he : σ₁' x = x := σ₁'.injective (h1_fix (σ₁' x) hn)
          exact hn (he.symm ▸ hx)
        rw [hρ2_fix1 x hx, hρ2_fix1 (σ₁' x) hsx]
      · have hρx : ρ₂ x ∉ B₁ := fun hm => hx (ρ₂.injective (hρ2_fix1 (ρ₂ x) hm) ▸ hm)
        rw [h1_fix x hx, h1_fix (ρ₂ x) hρx]
    have hρ1_fix2 : ∀ x ∈ B₂, ρ₁ x = x := fun x hx =>
      embPerm_apply_notMem (z10_fInj f₁) τ₁ (fun i he => Finset.disjoint_right.mp hdisj hx (he ▸ (f₁.1 i).2))
    have hρ1_comm_ρ2 : ρ₁ * ρ₂ = ρ₂ * ρ₁ := by
      apply Equiv.ext; intro x; simp only [Perm.mul_apply]
      by_cases hx : x ∈ B₁
      · have hρx : ρ₁ x ∈ B₁ := by
          by_cases hm : ∃ i, (f₁.1 i).1 = x
          · obtain ⟨i, hi⟩ := hm; rw [← hi, embPerm_apply_mem]; exact (f₁.1 (τ₁ i)).2
          · push Not at hm; rw [embPerm_apply_notMem (z10_fInj f₁) τ₁ hm]; exact hx
        rw [hρ2_fix1 x hx, hρ2_fix1 (ρ₁ x) hρx]
      · by_cases hx2 : x ∈ B₂
        · have hρx : ρ₂ x ∈ B₂ := by
            by_cases hm : ∃ i, (f₂.1 i).1 = x
            · obtain ⟨i, hi⟩ := hm; rw [← hi, embPerm_apply_mem]; exact (f₂.1 (τ₂ i)).2
            · push Not at hm; rw [embPerm_apply_notMem (z10_fInj f₂) τ₂ hm]; exact hx2
          rw [hρ1_fix2 x hx2, hρ1_fix2 (ρ₂ x) hρx]
        · have h1x : ρ₁ x = x := embPerm_apply_notMem (z10_fInj f₁) τ₁ (fun i he => hx (he ▸ (f₁.1 i).2))
          have h2x : ρ₂ x = x := embPerm_apply_notMem (z10_fInj f₂) τ₂ (fun i he => hx2 (he ▸ (f₂.1 i).2))
          rw [h2x, h1x, h2x]
    have hperm_eq : (((σ₁' * ρ₁).trans ((σ₂' * ρ₂).trans σ₃)).trans π₀) =
        (((σ₁'.trans (σ₂'.trans σ₃)).trans π₀) * ρ₁ * ρ₂) := by
      change π₀ * σ₃ * (σ₂' * ρ₂) * (σ₁' * ρ₁) = π₀ * σ₃ * σ₂' * σ₁' * ρ₁ * ρ₂
      rw [show π₀ * σ₃ * (σ₂' * ρ₂) * (σ₁' * ρ₁) = π₀ * σ₃ * σ₂' * (ρ₂ * σ₁') * ρ₁ by group,
        hρ2_comm_σ1, show π₀ * σ₃ * σ₂' * (σ₁' * ρ₂) * ρ₁ = π₀ * σ₃ * σ₂' * σ₁' * (ρ₂ * ρ₁) by group,
        ← hρ1_comm_ρ2]; group
    rw [hperm_eq]; simp [mul_inv_cancel_right]
  simp_rw [hcancel]
  have hsum_swap : ∀ (f : Perm (Tor l) → Perm (Tor l) → Perm (Tor l) →
      {g // g ∈ injTuples k B₁} → {g // g ∈ injTuples k B₂} → Perm (Fin k) → Perm (Fin k) → ℝ),
      (∑ σ₁, ∑ σ₂, ∑ σ₃, ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
        ∑ τ₁, ∑ τ₂, f σ₁ σ₂ σ₃ f₁ f₂ τ₁ τ₂) =
      ∑ σ₃, ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
        ∑ τ₁, ∑ τ₂, ∑ σ₁, ∑ σ₂, f σ₁ σ₂ σ₃ f₁ f₂ τ₁ τ₂ := fun f => by
    conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₃ _ => ?_
    conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hlhs_pull :
      (∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l), ∑ σ₃ : Perm (Tor l),
        ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
        ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach, ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          edgeWt l E₃ t σ₃ * edgeWt l (intEdges l r z₁) t (σ₁ * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) *
          edgeWt l (intEdges l r z₂) t (σ₂ * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) *
          (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀)) =
      ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
      ∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l), ∑ σ₃ : Perm (Tor l),
        ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach, ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          edgeWt l E₃ t σ₃ * edgeWt l (intEdges l r z₁) t (σ₁ * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) *
          edgeWt l (intEdges l r z₂) t (σ₂ * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) *
          (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) := by
    simp_rw [← Finset.mul_sum]
  have hrhs_pull :
      (∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l), ∑ σ₃ : Perm (Tor l),
        edgeWt l (intEdges l r z₁) t σ₁ * edgeWt l (intEdges l r z₂) t σ₂ * edgeWt l E₃ t σ₃ *
        (((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
          ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
            (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
              (2 : ℝ) ^ ((numCyc (((σ₁.trans (σ₂.trans σ₃)).trans π₀) *
                embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ *
                embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
                (numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) : ℤ))) *
        (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀)) =
      ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
        ∑ σ₁ : Perm (Tor l), ∑ σ₂ : Perm (Tor l), ∑ σ₃ : Perm (Tor l),
          ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
            ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
              edgeWt l E₃ t σ₃ * edgeWt l (intEdges l r z₁) t σ₁ * edgeWt l (intEdges l r z₂) t σ₂ *
              (2 : ℝ) ^ numCyc (((σ₁.trans (σ₂.trans σ₃)).trans π₀) *
                embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ *
                embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ =>
      Finset.sum_congr rfl fun σ₃ _ => Finset.sum_congr rfl fun f₁ _ =>
      Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun τ₁ _ =>
      Finset.sum_congr rfl fun τ₂ _ => ?_
    have h2 : (2 : ℝ) ^ numCyc (((σ₁.trans (σ₂.trans σ₃)).trans π₀) *
        embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ * embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) =
        (2 : ℝ) ^ numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) *
        (2 : ℝ) ^ ((numCyc (((σ₁.trans (σ₂.trans σ₃)).trans π₀) *
          embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ * embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
          (numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀) : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (numCyc _), ← zpow_natCast (2 : ℝ) (numCyc ((σ₁.trans (σ₂.trans σ₃)).trans π₀)),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [h2]; ring
  rw [hlhs_pull, hrhs_pull]
  refine congrArg _ ?_
  rw [hsum_swap, hsum_swap]
  exact Finset.sum_congr rfl fun σ₃ _ => Finset.sum_congr rfl fun f₁ _ =>
    Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun τ₁ _ =>
    Finset.sum_congr rfl fun τ₂ _ => hreind2 f₁ f₂ τ₁ τ₂ σ₃



private lemma z10_cov_two_L2 {l r k : ℕ} {t : ℝ} (z₁ z₂ : Tor l) (n : ℕ) (e : Fin n → Edge l) :
    let B₁ := boxSet l r z₁; let B₂ := boxSet l r z₂
    z10_Lω l r k t z₁ n e * z10_Lω l r k t z₂ n e =
    if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then
      ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
        ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
          (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
            edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (net e) * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) /
              edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (net e)) *
            (edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (net e) * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) /
              edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (net e)))
    else 0 := by
  intro B₁ B₂; dsimp only [z10_Lω]
  by_cases h1 : ∀ i, e i ∉ bdryEdges l r z₁
  · by_cases h2 : ∀ i, e i ∉ bdryEdges l r z₂
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      calc _ = (((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹) *
            ((∑ f₁ ∈ (injTuples k B₁).attach, (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k),
                edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (net e) * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) /
                edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (net e))) *
             (∑ f₂ ∈ (injTuples k B₂).attach, (k.factorial : ℝ)⁻¹ * ∑ τ₂ : Perm (Fin k),
                edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (net e) * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) /
                edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (net e)))) := by ring
        _ = _ := by
            congr 1; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun f₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f₂ _ => ?_
            calc _ = ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) *
                  ((∑ τ₁ : Perm (Fin k), edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (net e) * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) /
                      edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ (net e))) *
                   (∑ τ₂ : Perm (Fin k), edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (net e) * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) /
                      edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ (net e)))) := by ring
              _ = _ := by
                  congr 1; rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun τ₁ _ => Finset.mul_sum _ _ _
    · simp [h1, h2]
  · simp [h1]

lemma z10_cov_two {l r k : ℕ} {β t : ℝ} (ht_pos : 0 < t)
    (z₁ z₂ : Tor l) (hdisj : Disjoint (boxSet l r z₁) (boxSet l r z₂))
    (hint_pos1 : ∀ σ : Perm (Tor l), (∀ x, x ∉ boxSet l r z₁ → σ x = x) → 0 < edgeWt l (intEdges l r z₁) t σ)
    (hint_pos2 : ∀ σ : Perm (Tor l), (∀ x, x ∉ boxSet l r z₂ → σ x = x) → 0 < edgeWt l (intEdges l r z₂) t σ) :
    z10_Eω l β t (fun _ n e => z10_Lω l r k t z₁ n e * z10_Lω l r k t z₂ n e) =
    z10_Eω l β t (fun π₀ _ e =>
      (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then (1 : ℝ) else 0) *
      ((injTuples k (boxSet l r z₁)).card : ℝ)⁻¹ * ((injTuples k (boxSet l r z₂)).card : ℝ)⁻¹ *
      ∑ f₁ ∈ (injTuples k (boxSet l r z₁)).attach, ∑ f₂ ∈ (injTuples k (boxSet l r z₂)).attach,
        (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc (((net e).trans π₀) *
            embPerm (fun i => (f₁.1 i).1) (fun i j h => (mem_filter.mp f₁.2).2 (Subtype.ext h)) τ₁ *
            embPerm (fun i => (f₂.1 i).1) (fun i j h => (mem_filter.mp f₂.2).2 (Subtype.ext h)) τ₂) : ℤ) -
            (numCyc ((net e).trans π₀) : ℤ))) := by
  let B₁ := boxSet l r z₁; let B₂ := boxSet l r z₂
  let H1 : Perm (Tor l) → Perm (Tor l) → ℝ := fun _ τ =>
    ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
      ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
        (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ τ * (embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)⁻¹) /
            edgeWt l (intEdges l r z₁) t (z10_restrictBox (r := r) z₁ τ) *
          (edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ τ * (embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂)⁻¹) /
            edgeWt l (intEdges l r z₂) t (z10_restrictBox (r := r) z₂ τ))
  let H2 : Perm (Tor l) → Perm (Tor l) → ℝ := fun π₀ τ =>
    ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
      ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
        (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc ((τ.trans π₀) *
            embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ *
            embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
            (numCyc (τ.trans π₀) : ℤ))
  have hL2 : z10_Eω l β t (fun _ n e => z10_Lω l r k t z₁ n e * z10_Lω l r k t z₂ n e) =
      z10_Eω l β t (fun π₀ _ e => if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then H1 π₀ (net e) else 0) :=
    congrArg _ (funext fun _ => funext fun n => funext fun e => z10_cov_two_L2 z₁ z₂ n e)
  have hR2 : z10_Eω l β t (fun π₀ _ e =>
      (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then (1 : ℝ) else 0) *
      ((injTuples k B₁).card : ℝ)⁻¹ * ((injTuples k B₂).card : ℝ)⁻¹ *
      ∑ f₁ ∈ (injTuples k B₁).attach, ∑ f₂ ∈ (injTuples k B₂).attach,
        (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          (2 : ℝ) ^ ((numCyc (((net e).trans π₀) *
            embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ *
            embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
            (numCyc ((net e).trans π₀) : ℤ))) =
      z10_Eω l β t (fun π₀ _ e => if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then H2 π₀ (net e) else 0) := by
    refine congrArg _ (funext fun π₀ => funext fun n => funext fun e => ?_)
    dsimp only [H2]
    by_cases h : (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂)
    · rw [ite_eq_left h, ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_right h]; ring
  rw [hL2, hR2, z10_nb_two (r := r) (β := β) ht_pos z₁ z₂ hdisj H1,
    z10_nb_two (r := r) (β := β) ht_pos z₁ z₂ hdisj H2]
  exact congrArg _ (Finset.sum_congr rfl fun π₀ _ =>
    congrArg _ (z10_cov_two_inner ht_pos z₁ z₂ hdisj hint_pos1 hint_pos2 π₀))

private lemma z10_E1_lem {l r k : ℕ} {β t δ c bdry_bd : ℝ}
    (hβ : 0 < β) (ht_pos : 0 < t) (hβt_nn : 0 ≤ β - t)
    (hr_le : r ≤ l + 2) (hk_le_card : k ≤ (r + 1) ^ 3)
    (ht2_lt : t < δ ^ 2 / (32 * (2 : ℝ) ^ (2 * k) * (bdry_bd + 1)))
    (hbdry_nn : 0 ≤ bdry_bd)
    (hj1' : ∀ z : Tor l, (torState l β * ((symBox l r z k - c • 1)ᵀ * (symBox l r z k - c • 1))).trace < (δ ^ 2 / 8) ^ 2)
    (hww_eq_edgeWt : ∀ π, ww l β π = edgeWt l univ β π)
    (hEω_bad_le : ∀ z, z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤ bdry_bd * t)
    (hint_lo : ∀ z σ, (∀ x, x ∉ boxSet l r z → σ x = x) → 0 < edgeWt l (intEdges l r z) t σ)
    (z : Tor l) :
    c - δ ^ 2 / 4 ≤ z10_Eω l β t (fun _ n e => z10_Lω l r k t z n e) := by
  have hcov := z10_cov_one (k := k) (β := β) ht_pos z (hint_lo z) (fun _ => 1)
  simp only [mul_one] at hcov
  rw [hcov]
  have hfull := (torState_mul_symBox_trace l r hβ.le z k).symm
  have hsub_K : ∀ π, |swapAvg l r k z (fun _ => 1) π| ≤ (2 : ℝ) ^ k := fun π => by
    dsimp only [swapAvg]
    have hcard_pos : 0 < (injTuples k (boxSet l r z)).card := by
      rw [card_injTuples, card_boxSet hr_le]; exact Nat.descFactorial_pos.mpr hk_le_card
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))]
    calc _ ≤ ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ _f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
            ∑ _τ : Perm (Fin k), (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => by
              rw [mul_one, ← zpow_natCast (2 : ℝ) k]
              exact zpow_le_zpow_right₀ (by norm_num) (numCyc_mul_embPerm_le π _ _ τ).1) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ k := by
          simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
          have h1 : ((injTuples k (boxSet l r z)).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
          have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp
  have hdiff := (z10_Eω_linear (l := l) (β := β) ht_pos
    (fun π₀ _ e => swapAvg l r k z (fun _ => 1) ((net e).trans π₀))
    (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then 1 else 0) * swapAvg l r k z (fun _ => 1) ((net e).trans π₀))
    ((2 : ℝ) ^ k) ((2 : ℝ) ^ k)
    (fun _ _ _ => hsub_K _)
    (fun _ _ _ => by rw [abs_mul]; split_ifs <;> simp [hsub_K _])).2
  have hbd_err : |z10_Eω l β t (fun π₀ _ e => swapAvg l r k z (fun _ => 1) ((net e).trans π₀) -
      (if ∀ i, e i ∉ bdryEdges l r z then 1 else 0) * swapAvg l r k z (fun _ => 1) ((net e).trans π₀))| ≤
      (2 : ℝ) ^ k * (bdry_bd * t) := by
    have h1 := z10_Eω_abs_le hβ ht_pos hβt_nn
      (fun π₀ _ e => swapAvg l r k z (fun _ => 1) ((net e).trans π₀) -
        (if ∀ i, e i ∉ bdryEdges l r z then 1 else 0) * swapAvg l r k z (fun _ => 1) ((net e).trans π₀))
      (fun _ _ e => (2 : ℝ) ^ k * (if ∀ i, e i ∉ bdryEdges l r z then 0 else 1))
      (2 * (2 : ℝ) ^ k) ((2 : ℝ) ^ k)
      (fun _ _ e => by
        by_cases hb : ∀ i, e i ∉ bdryEdges l r z
        · rw [ite_eq_left hb, one_mul, sub_self, abs_zero]; positivity
        · rw [ite_eq_right hb, zero_mul, sub_zero]
          exact (hsub_K _).trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]))
      (fun _ _ _ => by split_ifs <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)])
      (fun _ _ e => by
        by_cases hb : ∀ i, e i ∉ bdryEdges l r z
        · rw [ite_eq_left hb, ite_eq_left hb, one_mul, sub_self, abs_zero, mul_zero]
        · rw [ite_eq_right hb, ite_eq_right hb, zero_mul, sub_zero, mul_one]; exact hsub_K _)
    rw [z10_Eω_smul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hEω_bad_le z) (by positivity))
  have htr_near : |(torState l β * symBox l r z k).trace - c| < δ ^ 2 / 8 := by
    have hcs := qCauchySchwarz (torState l β) (torState_isHermitian l β) (torState_pos l β)
      1 (symBox l r z k - c • 1)
    have h1 : (torState l β * ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ)ᵀ * 1)).trace = 1 := by
      simp [torState_trace l hβ.le]
    rw [h1, one_mul, transpose_one, one_mul] at hcs
    have hsub : (torState l β * symBox l r z k).trace - c = (torState l β * (symBox l r z k - c • 1)).trace := by
      rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        torState_trace l hβ.le, mul_one]
    rw [hsub]
    have hsq : ((torState l β * (symBox l r z k - c • 1)).trace) ^ 2 < (δ ^ 2 / 8) ^ 2 :=
      hcs.trans_lt (hj1' z)
    exact abs_lt.mpr (by constructor <;> nlinarith)
  have htr_eq : z10_Eω l β t (fun π₀ _ e => swapAvg l r k z (fun _ => 1) ((net e).trans π₀)) =
      (torState l β * symBox l r z k).trace := by
    rw [z10_Eω_of_perm hww_eq_edgeWt]
    unfold swapAvg; simp only [mul_one]; exact hfull
  have hsmall : (2 : ℝ) ^ k * (bdry_bd * t) < δ ^ 2 / 16 := by
    have h2kk : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * (2 : ℝ) ^ (2 * k) * (bdry_bd + 1))).mp ht2_lt
    have hmul : (2 : ℝ) ^ k * (bdry_bd * t) ≤ (2 : ℝ) ^ (2 * k) * ((bdry_bd + 1) * t) :=
      mul_le_mul h2kk (by nlinarith [ht_pos]) (by positivity) (by positivity)
    rw [show t * (32 * (2 : ℝ) ^ (2 * k) * (bdry_bd + 1)) = 32 * ((2 : ℝ) ^ (2 * k) * ((bdry_bd + 1) * t)) by ring] at hdiv
    linarith [sq_nonneg δ]
  have hsub_val : z10_Eω l β t (fun π₀ _ e => swapAvg l r k z (fun _ => 1) ((net e).trans π₀)) -
      z10_Eω l β t (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then 1 else 0) * swapAvg l r k z (fun _ => 1) ((net e).trans π₀)) =
      z10_Eω l β t (fun π₀ _ e => swapAvg l r k z (fun _ => 1) ((net e).trans π₀) -
        (if ∀ i, e i ∉ bdryEdges l r z then 1 else 0) * swapAvg l r k z (fun _ => 1) ((net e).trans π₀)) := hdiff.symm
  have h1 := (abs_le.mp hbd_err).2
  have h2 := (abs_lt.mp htr_near).1
  rw [← hsub_val, htr_eq] at h1
  linarith [h1, h2, hsmall, sq_nonneg δ]

private lemma z10_E2_pair_lem {l r k : ℕ} {β t δ c bdry_bd : ℝ}
    (hβ : 0 < β) (ht_pos : 0 < t) (hβt_nn : 0 ≤ β - t)
    (hr_le : r ≤ l + 2) (hk_le_card : k ≤ (r + 1) ^ 3)
    (ht2_lt : t < δ ^ 2 / (32 * (2 : ℝ) ^ (2 * k) * (bdry_bd + 1)))
    (hbdry_nn : 0 ≤ bdry_bd)
    (hj2' : ∀ z₁ z₂ : Tor l, |(torState l β * (symBox l r z₁ k * symBox l r z₂ k)).trace - c ^ 2| < δ ^ 2 / 8)
    (hww_eq_edgeWt : ∀ π, ww l β π = edgeWt l univ β π)
    (hEω_bad_le : ∀ z, z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤ bdry_bd * t)
    (hint_lo : ∀ z σ, (∀ x, x ∉ boxSet l r z → σ x = x) → 0 < edgeWt l (intEdges l r z) t σ)
    (z₁ z₂ : Tor l) (hdisj : Disjoint (boxSet l r z₁) (boxSet l r z₂)) :
    z10_Eω l β t (fun _ n e => z10_Lω l r k t z₁ n e * z10_Lω l r k t z₂ n e) ≤ c ^ 2 + 3 * δ ^ 2 / 16 := by
  rw [z10_cov_two (β := β) ht_pos z₁ z₂ hdisj (hint_lo z₁) (hint_lo z₂)]
  let K2 : Perm (Tor l) → ℝ := fun π =>
    ((injTuples k (boxSet l r z₁)).card : ℝ)⁻¹ * ((injTuples k (boxSet l r z₂)).card : ℝ)⁻¹ *
    ∑ f₁ ∈ (injTuples k (boxSet l r z₁)).attach, ∑ f₂ ∈ (injTuples k (boxSet l r z₂)).attach,
      (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
        (2 : ℝ) ^ ((numCyc (π *
          embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ *
          embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
          (numCyc π : ℤ))
  have hK2_bd : ∀ π, |K2 π| ≤ (2 : ℝ) ^ (2 * k) := fun π => by
    have hc1 : 0 < (injTuples k (boxSet l r z₁)).card := by
      rw [card_injTuples, card_boxSet hr_le]; exact Nat.descFactorial_pos.mpr hk_le_card
    have hc2 : 0 < (injTuples k (boxSet l r z₂)).card := by
      rw [card_injTuples, card_boxSet hr_le]; exact Nat.descFactorial_pos.mpr hk_le_card
    dsimp only [K2]
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)))]
    have hpow_le : ∀ (f₁ : {g // g ∈ injTuples k (boxSet l r z₁)})
        (f₂ : {g // g ∈ injTuples k (boxSet l r z₂)}) (τ₁ τ₂ : Perm (Fin k)),
        (2 : ℝ) ^ ((numCyc (π *
          embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ *
          embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
          (numCyc π : ℤ)) ≤ (2 : ℝ) ^ (2 * k) := fun f₁ f₂ τ₁ τ₂ => by
      have h1 := (numCyc_mul_embPerm_le π (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁).1
      have h2 := (numCyc_mul_embPerm_le (π * embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁)
        (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂).1
      rw [← zpow_natCast (2 : ℝ) (2 * k)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc _ ≤ ((injTuples k (boxSet l r z₁)).card : ℝ)⁻¹ * ((injTuples k (boxSet l r z₂)).card : ℝ)⁻¹ *
          ∑ _f₁ ∈ (injTuples k (boxSet l r z₁)).attach, ∑ _f₂ ∈ (injTuples k (boxSet l r z₂)).attach,
            (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ *
            ∑ _τ₁ : Perm (Fin k), ∑ _τ₂ : Perm (Fin k), (2 : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f₁ _ =>
            Finset.sum_le_sum fun f₂ _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun τ₁ _ => Finset.sum_le_sum fun τ₂ _ => hpow_le _ _ _ _)
              (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (2 * k) := by
          simp only [Finset.sum_const, Finset.card_attach, card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          have h1 : ((injTuples k (boxSet l r z₁)).card : ℝ) ≠ 0 := by exact_mod_cast hc1.ne'
          have h2 : ((injTuples k (boxSet l r z₂)).card : ℝ) ≠ 0 := by exact_mod_cast hc2.ne'
          have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp
  have hK2_eq : z10_Eω l β t (fun π₀ _ e => K2 ((net e).trans π₀)) =
      (torState l β * (symBox l r z₁ k * symBox l r z₂ k)).trace := by
    rw [z10_Eω_of_perm hww_eq_edgeWt, ← torState_mul_symBox_two_trace l r hβ.le z₁ z₂ k]
  have htr_near : |z10_Eω l β t (fun π₀ _ e => K2 ((net e).trans π₀)) - c ^ 2| < δ ^ 2 / 8 := by
    rw [hK2_eq]; exact hj2' z₁ z₂
  have hbd_err : z10_Eω l β t (fun π₀ _ e =>
      (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then (1 : ℝ) else 0) * K2 ((net e).trans π₀)) -
      z10_Eω l β t (fun π₀ _ e => K2 ((net e).trans π₀)) ≤ 2 * (2 : ℝ) ^ (2 * k) * (bdry_bd * t) := by
    have h1 := z10_Eω_abs_le hβ ht_pos hβt_nn
      (fun π₀ _ e => (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then (1 : ℝ) else 0) * K2 ((net e).trans π₀) - K2 ((net e).trans π₀))
      (fun _ _ e => (2 : ℝ) ^ (2 * k) * ((if ∀ i, e i ∉ bdryEdges l r z₁ then (0 : ℝ) else 1) +
        (if ∀ i, e i ∉ bdryEdges l r z₂ then (0 : ℝ) else 1)))
      (2 * (2 : ℝ) ^ (2 * k)) (2 * (2 : ℝ) ^ (2 * k))
      (fun π₀ _ e => by
        by_cases h : (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂)
        · rw [ite_eq_left h, one_mul, sub_self, abs_zero]; positivity
        · rw [ite_eq_right h, zero_mul, zero_sub, abs_neg]
          linarith [hK2_bd ((net e).trans π₀), show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity])
      (fun _ _ _ => by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))]
        split_ifs <;> linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity])
      (fun π₀ _ e => by
        by_cases ha : ∀ i, e i ∉ bdryEdges l r z₁ <;> by_cases hb : ∀ i, e i ∉ bdryEdges l r z₂
        · simp [ha, hb]
        · rw [ite_eq_right (fun h => hb h.2), ite_eq_left ha, ite_eq_right hb,
            zero_mul, zero_sub, abs_neg, zero_add, mul_one]
          exact hK2_bd _
        · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha, ite_eq_left hb,
            zero_mul, zero_sub, abs_neg, add_zero, mul_one]
          exact hK2_bd _
        · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha, ite_eq_right hb,
            zero_mul, zero_sub, abs_neg]
          linarith [hK2_bd ((net e).trans π₀), show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity])
    have hlin_sub := (z10_Eω_linear (l := l) (β := β) ht_pos
      (fun π₀ _ e => (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then (1 : ℝ) else 0) * K2 ((net e).trans π₀))
      (fun π₀ _ e => K2 ((net e).trans π₀)) ((2 : ℝ) ^ (2 * k)) ((2 : ℝ) ^ (2 * k))
      (fun _ _ _ => by rw [abs_mul]; split_ifs <;> simp [hK2_bd _])
      (fun _ _ _ => hK2_bd _)).2
    rw [hlin_sub] at h1
    have hlin_add := (z10_Eω_linear (l := l) (β := β) ht_pos
      (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z₁ then (0 : ℝ) else 1)
      (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z₂ then (0 : ℝ) else 1) 1 1
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)).1
    rw [z10_Eω_smul ((2 : ℝ) ^ (2 * k)), hlin_add] at h1
    exact (le_abs_self _).trans (h1.trans (by
      have hb1 := hEω_bad_le z₁; have hb2 := hEω_bad_le z₂
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity]))
  have hsmall : 2 * (2 : ℝ) ^ (2 * k) * (bdry_bd * t) < δ ^ 2 / 16 := by
    have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * (2 : ℝ) ^ (2 * k) * (bdry_bd + 1))).mp ht2_lt
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity, ht_pos]
  have hEq_K2 : z10_Eω l β t (fun π₀ _ e =>
      (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then (1 : ℝ) else 0) * K2 ((net e).trans π₀)) =
      z10_Eω l β t (fun π₀ _ e => (if (∀ i, e i ∉ bdryEdges l r z₁) ∧ (∀ i, e i ∉ bdryEdges l r z₂) then (1 : ℝ) else 0) *
        ((injTuples k (boxSet l r z₁)).card : ℝ)⁻¹ * ((injTuples k (boxSet l r z₂)).card : ℝ)⁻¹ *
        ∑ f₁ ∈ (injTuples k (boxSet l r z₁)).attach, ∑ f₂ ∈ (injTuples k (boxSet l r z₂)).attach,
          (k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
            (2 : ℝ) ^ ((numCyc (((net e).trans π₀) *
              embPerm (fun i => (f₁.1 i).1) (z10_fInj f₁) τ₁ * embPerm (fun i => (f₂.1 i).1) (z10_fInj f₂) τ₂) : ℤ) -
              (numCyc ((net e).trans π₀) : ℤ))) := by
    congr 1; funext π₀ n e; dsimp only [K2]; ring
  rw [← hEq_K2]
  linarith [(abs_lt.mp htr_near).2]

private lemma z10_cs_F_lem {l : ℕ} {β t δ c M : ℝ}
    (hβ : 0 < β) (ht_pos : 0 < t) (hβt_nn : 0 ≤ β - t)
    (hδ_pos : 0 < δ) (hc0 : 0 ≤ c) (hM_pos : 0 < M)
    (Lbar : Perm (Tor l) → ∀ n, (Fin n → Edge l) → ℝ)
    (hLbar_bd : ∀ π₀ n e, |Lbar π₀ n e| ≤ M)
    (hE1_one : z10_Eω l β t (fun _ _ _ => (1 : ℝ)) = 1)
    (hvar : z10_Eω l β t (fun π₀ n e => (Lbar π₀ n e - c) ^ 2) < δ ^ 2)
    (F : Perm (Tor l) → ℝ) (hF : ∀ π, |F π| ≤ 1) :
    |z10_Eω l β t (fun π₀ n e => (Lbar π₀ n e - c) * F ((net e).trans π₀))| < δ := by
  have hZpos : 0 < tot l β (wt 0) := tot_pos hβ.le
  let H : Perm (Tor l) → ∀ n, (Fin n → Edge l) → ℝ := fun π₀ n e =>
    (Lbar π₀ n e - c) * F ((net e).trans π₀)
  have hH_bd : ∀ π₀ n e, |H π₀ n e| ≤ M + c := fun π₀ n e => by
    dsimp only [H]; rw [abs_mul]
    calc |Lbar π₀ n e - c| * |F _| ≤ (M + c) * 1 := mul_le_mul
          ((abs_sub _ _).trans (add_le_add (hLbar_bd π₀ n e) (abs_of_nonneg hc0).le))
          (hF _) (abs_nonneg _) (by linarith)
      _ = M + c := mul_one _
  set a := z10_Eω l β t H
  have hnn : 0 ≤ z10_Eω l β t (fun π₀ n e => (H π₀ n e - a) ^ 2) := by
    dsimp only [z10_Eω]
    exact mul_nonneg (inv_nonneg.mpr hZpos.le) (Finset.sum_nonneg fun π₀ _ =>
      mul_nonneg (edgeWt_nonneg univ hβt_nn π₀) (tsum_nonneg fun n => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (by positivity))))
  have hexp : (fun π₀ n e => (H π₀ n e - a) ^ 2) =
      fun π₀ n e => (H π₀ n e ^ 2 - 2 * a * H π₀ n e) + a ^ 2 * 1 := by
    funext π₀ n e; ring
  rw [hexp, (z10_Eω_linear (l := l) (β := β) ht_pos _ _ ((M + c) ^ 2 + 2 * |a| * (M + c)) (a ^ 2)
    (fun π₀ n e => by
      have h1 := hH_bd π₀ n e
      have h2 : |H π₀ n e ^ 2| ≤ (M + c) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : |2 * a * H π₀ n e| ≤ 2 * |a| * (M + c) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact (abs_sub _ _).trans (add_le_add h2 h3))
    (fun _ _ _ => by rw [mul_one, abs_of_nonneg (sq_nonneg a)])).1,
    (z10_Eω_linear (l := l) (β := β) ht_pos _ _ ((M + c) ^ 2) (2 * |a| * (M + c))
      (fun π₀ n e => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_bd π₀ n e) 2)
      (fun π₀ n e => by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (hH_bd π₀ n e) (by positivity))).2,
    z10_Eω_smul, z10_Eω_smul, hE1_one, mul_one] at hnn
  have hsq_le : z10_Eω l β t (fun π₀ n e => H π₀ n e ^ 2) ≤ z10_Eω l β t (fun π₀ n e => (Lbar π₀ n e - c) ^ 2) := by
    have h1 := z10_Eω_abs_le hβ ht_pos hβt_nn (fun π₀ n e => H π₀ n e ^ 2) (fun π₀ n e => (Lbar π₀ n e - c) ^ 2)
      ((M + c) ^ 2) ((M + c) ^ 2)
      (fun π₀ n e => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_bd π₀ n e) 2)
      (fun π₀ n e => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hLbar_bd π₀ n e) (abs_of_nonneg hc0).le)) 2)
      (fun π₀ n e => by
        dsimp only [H]; rw [abs_of_nonneg (sq_nonneg _), mul_pow]
        have hF2 : F ((net e).trans π₀) ^ 2 ≤ 1 := by
          rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hF _) 2
        nlinarith [sq_nonneg (Lbar π₀ n e - c)])
    exact (le_abs_self _).trans h1
  have ha2 : a ^ 2 < δ ^ 2 := by nlinarith
  exact abs_lt.mpr (by constructor <;> nlinarith)

private lemma z10_LF_eq_lem {l r k : ℕ} {β t M : ℝ}
    (ht_pos : 0 < t) (hM_pos : 0 < M)
    (hLω_nn : ∀ z n e, 0 ≤ z10_Lω l r k t z n e)
    (hLω_bd : ∀ z n e, z10_Lω l r k t z n e ≤ M)
    (hint_lo : ∀ z σ, (∀ x, x ∉ boxSet l r z → σ x = x) → 0 < edgeWt l (intEdges l r z) t σ)
    (F : Perm (Tor l) → ℝ) (hF : ∀ π, |F π| ≤ 1) :
    let Lbar : Perm (Tor l) → ∀ n, (Fin n → Edge l) → ℝ := fun _ n e =>
      (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Lω l r k t z n e
    z10_Eω l β t (fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀)) =
    (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      z10_Eω l β t (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then (1 : ℝ) else 0) *
        swapAvg l r k z F ((net e).trans π₀)) := by
  intro Lbar
  have hrw : (fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀)) =
      fun π₀ n e => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Lω l r k t z n e * F ((net e).trans π₀) := by
    funext π₀ n e; dsimp only [Lbar]; rw [mul_assoc, Finset.sum_mul]
  rw [hrw, z10_Eω_smul]
  congr 1
  have hsum_z : ∀ S : Finset (Tor l),
      z10_Eω l β t (fun π₀ n e => ∑ z ∈ S, z10_Lω l r k t z n e * F ((net e).trans π₀)) =
      ∑ z ∈ S, z10_Eω l β t (fun π₀ n e => z10_Lω l r k t z n e * F ((net e).trans π₀)) := by
    intro S; induction S using Finset.induction_on with
    | empty => dsimp only [z10_Eω]; simp
    | @insert a S ha ih =>
      have h := (z10_Eω_linear (l := l) (β := β) ht_pos (fun π₀ n e => z10_Lω l r k t a n e * F ((net e).trans π₀))
        (fun π₀ n e => ∑ z ∈ S, z10_Lω l r k t z n e * F ((net e).trans π₀)) M ((S.card : ℝ) * M)
        (fun π₀ n e => by
          rw [abs_mul, abs_of_nonneg (hLω_nn _ _ _)]
          calc _ ≤ M * 1 := mul_le_mul (hLω_bd _ _ _) (hF _) (abs_nonneg _) hM_pos.le
            _ = M := mul_one M)
        (fun π₀ n e => by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ z ∈ S, |z10_Lω l r k t z n e * F ((net e).trans π₀)|
              ≤ ∑ _z ∈ S, M := Finset.sum_le_sum fun z _ => by
                rw [abs_mul, abs_of_nonneg (hLω_nn _ _ _)]
                exact (mul_le_mul (hLω_bd _ _ _) (hF _) (abs_nonneg _) hM_pos.le).trans_eq (mul_one M)
            _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul])).1
      simp_rw [Finset.sum_insert ha]; rw [h, ih]
  rw [hsum_z univ]
  exact Finset.sum_congr rfl fun z _ => (z10_cov_one (β := β) ht_pos z (hint_lo z) F)

private lemma z10_bd_avg_z {l r k : ℕ} {β t bdry_bd : ℝ}
    (hβ : 0 < β) (ht_pos : 0 < t) (hβt_nn : 0 ≤ β - t)
    (hEω_bad_le : ∀ z, z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤ bdry_bd * t)
    (F : Perm (Tor l) → ℝ)
    (hK_bd : ∀ z π, |swapAvg l r k z F π| ≤ (2 : ℝ) ^ k)
    (z : Tor l) :
    |z10_Eω l β t (fun π₀ _ e => swapAvg l r k z F ((net e).trans π₀)) -
      z10_Eω l β t (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then (1 : ℝ) else 0) * swapAvg l r k z F ((net e).trans π₀))| ≤
      (2 : ℝ) ^ k * (bdry_bd * t) := by
  rw [← (z10_Eω_linear (l := l) (β := β) ht_pos (fun π₀ _ e => swapAvg l r k z F ((net e).trans π₀))
    (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then (1 : ℝ) else 0) * swapAvg l r k z F ((net e).trans π₀))
    ((2 : ℝ) ^ k) ((2 : ℝ) ^ k)
    (fun _ _ _ => hK_bd z _)
    (fun _ _ _ => by rw [abs_mul]; split_ifs <;> simp [hK_bd z _])).2]
  have ha := z10_Eω_abs_le hβ ht_pos hβt_nn
    (fun π₀ _ e => swapAvg l r k z F ((net e).trans π₀) -
      (if ∀ i, e i ∉ bdryEdges l r z then (1 : ℝ) else 0) * swapAvg l r k z F ((net e).trans π₀))
    (fun _ _ e => (2 : ℝ) ^ k * (if ∀ i, e i ∉ bdryEdges l r z then (0 : ℝ) else 1))
    (2 * (2 : ℝ) ^ k) ((2 : ℝ) ^ k)
    (fun _ _ e => by
      by_cases hb : ∀ i, e i ∉ bdryEdges l r z
      · rw [ite_eq_left hb, one_mul, sub_self, abs_zero]; positivity
      · rw [ite_eq_right hb, zero_mul, sub_zero]
        exact (hK_bd z _).trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]))
    (fun _ _ _ => by split_ifs <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)])
    (fun _ _ e => by
      by_cases hb : ∀ i, e i ∉ bdryEdges l r z
      · rw [ite_eq_left hb, ite_eq_left hb, one_mul, sub_self, abs_zero, mul_zero]
      · rw [ite_eq_right hb, ite_eq_right hb, zero_mul, sub_zero, mul_one]; exact hK_bd z _)
  rw [z10_Eω_smul] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left (hEω_bad_le z) (by positivity))

private lemma z10_swapAvg_Eω_sum {l r k : ℕ} {β t : ℝ} (ht_pos : 0 < t)
    (F : Perm (Tor l) → ℝ) (hK_bd : ∀ z π, |swapAvg l r k z F π| ≤ (2 : ℝ) ^ k) :
    z10_Eω l β t (fun π₀ _ e => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F ((net e).trans π₀)) =
    (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Eω l β t (fun π₀ _ e => swapAvg l r k z F ((net e).trans π₀)) := by
  rw [z10_Eω_smul ((Vol l : ℝ)⁻¹)]; congr 1
  have hsz : ∀ S : Finset (Tor l),
      z10_Eω l β t (fun π₀ _ e => ∑ z ∈ S, swapAvg l r k z F ((net e).trans π₀)) =
      ∑ z ∈ S, z10_Eω l β t (fun π₀ _ e => swapAvg l r k z F ((net e).trans π₀)) := by
    intro S; induction S using Finset.induction_on with
    | empty => dsimp only [z10_Eω]; simp
    | @insert a S ha ih =>
      have h := (z10_Eω_linear (l := l) (β := β) ht_pos (fun π₀ _ e => swapAvg l r k a F ((net e).trans π₀))
        (fun π₀ _ e => ∑ z ∈ S, swapAvg l r k z F ((net e).trans π₀))
        ((2 : ℝ) ^ k) ((S.card : ℝ) * (2 : ℝ) ^ k)
        (fun _ _ _ => hK_bd a _)
        (fun _ _ _ => by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact (Finset.sum_le_sum fun z _ => hK_bd z _).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))).1
      simp_rw [Finset.sum_insert ha]; rw [h, ih]
  exact hsz univ

private lemma z10_bd_avg_lem {l r k : ℕ} {β t bdry_bd M : ℝ}
    (hβ : 0 < β) (ht_pos : 0 < t) (hβt_nn : 0 ≤ β - t)
    (hr_le : r ≤ l + 2) (hk_le_card : k ≤ (r + 1) ^ 3)
    (hM_pos : 0 < M)
    (hww_eq_edgeWt : ∀ π, ww l β π = edgeWt l univ β π)
    (hEω_bad_le : ∀ z, z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤ bdry_bd * t)
    (hLω_nn : ∀ z n e, 0 ≤ z10_Lω l r k t z n e)
    (hLω_bd : ∀ z n e, z10_Lω l r k t z n e ≤ M)
    (hint_lo : ∀ z σ, (∀ x, x ∉ boxSet l r z → σ x = x) → 0 < edgeWt l (intEdges l r z) t σ)
    (F : Perm (Tor l) → ℝ) (hF : ∀ π, |F π| ≤ 1) :
    let Lbar : Perm (Tor l) → ∀ n, (Fin n → Edge l) → ℝ := fun _ n e =>
      (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Lω l r k t z n e
    |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) -
      z10_Eω l β t (fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀))| ≤ (2 : ℝ) ^ k * (bdry_bd * t) := by
  intro Lbar
  -- Compare z10_Eω l β t[Lbar * F] to av[avg_z swapAvg z F]
  have hLF_eq := z10_LF_eq_lem (β := β) ht_pos hM_pos hLω_nn hLω_bd hint_lo F hF
  have hK_bd : ∀ z π, |swapAvg l r k z F π| ≤ (2 : ℝ) ^ k := fun z π => by
    dsimp only [swapAvg]
    have hcard_pos : 0 < (injTuples k (boxSet l r z)).card := by
      rw [card_injTuples, card_boxSet hr_le]; exact Nat.descFactorial_pos.mpr hk_le_card
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ _f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
            ∑ _τ : Perm (Fin k), (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun f _ => by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun τ _ => by
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  have hp : (2 : ℝ) ^ ((numCyc (π * embPerm (fun i => (f.1 i).1) (z10_fInj f) τ) : ℤ) - (numCyc π : ℤ)) ≤ (2 : ℝ) ^ k := by
                    rw [← zpow_natCast (2 : ℝ) k]
                    exact zpow_le_zpow_right₀ (by norm_num) (numCyc_mul_embPerm_le π _ _ τ).1
                  calc _ ≤ (2 : ℝ) ^ k * 1 := mul_le_mul hp (hF _) (abs_nonneg _) (by positivity)
                    _ = (2 : ℝ) ^ k := mul_one _)) (by positivity))) (by positivity)
      _ = (2 : ℝ) ^ k := by
          simp only [Finset.sum_const, Finset.card_attach, card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          have h1 : ((injTuples k (boxSet l r z)).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
          have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp
  have hbd_avg : |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) -
      z10_Eω l β t (fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀))| ≤ (2 : ℝ) ^ k * (bdry_bd * t) := by
    rw [← z10_Eω_of_perm hww_eq_edgeWt (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π), hLF_eq]
    have h1 := z10_swapAvg_Eω_sum (β := β) ht_pos F hK_bd
    rw [h1, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    calc (Vol l : ℝ)⁻¹ * |∑ z : Tor l, (z10_Eω l β t (fun π₀ _ e => swapAvg l r k z F ((net e).trans π₀)) -
            z10_Eω l β t (fun π₀ _ e => (if ∀ i, e i ∉ bdryEdges l r z then (1 : ℝ) else 0) * swapAvg l r k z F ((net e).trans π₀)))|
        ≤ (Vol l : ℝ)⁻¹ * ∑ _z : Tor l, ((2 : ℝ) ^ k * (bdry_bd * t)) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun z _ => z10_bd_avg_z hβ ht_pos hβt_nn hEω_bad_le F hK_bd z)) (by positivity)
      _ = (2 : ℝ) ^ k * (bdry_bd * t) := by
          rw [Finset.sum_const, Finset.card_univ, card_tor, nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast (vol_pos l).ne')]
  exact hbd_avg

private lemma z10_finish_lem {l r k d : ℕ} {β t δ ε c bdry_bd overlap_c M : ℝ}
    (hβ : 0 < β) (ht_pos : 0 < t) (hβt_nn : 0 ≤ β - t)
    (hδ_pos : 0 < δ) (hδ_leε : δ ≤ ε / 4) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hr_le : r ≤ l + 2) (hk_le_card : k ≤ (r + 1) ^ 3)
    (hbdry_nn : 0 ≤ bdry_bd) (hoc_eq : overlap_c = ((2 * r + 1 : ℕ) : ℝ) ^ 3)
    (hM_eq : M = 2 * (d.factorial : ℝ) * (2 / t) ^ d) (hM_pos : 0 < M)
    (ht1_lt : t < min 1 (δ / (2 * (2 : ℝ) ^ k * (bdry_bd + 1))))
    (ht2_lt : t < δ ^ 2 / (32 * (2 : ℝ) ^ (2 * k) * (bdry_bd + 1)))
    (hov_lt : overlap_c / (Vol l : ℝ) * ((d.factorial : ℝ) * (2 / t) ^ d) ^ 2 < δ ^ 2 / 64)
    (hj1' : ∀ z : Tor l, (torState l β * ((symBox l r z k - c • 1)ᵀ * (symBox l r z k - c • 1))).trace < (δ ^ 2 / 8) ^ 2)
    (hj2' : ∀ z₁ z₂ : Tor l, |(torState l β * (symBox l r z₁ k * symBox l r z₂ k)).trace - c ^ 2| < δ ^ 2 / 8)
    (hww_eq_edgeWt : ∀ π, ww l β π = edgeWt l univ β π)
    (hEω_bad_le : ∀ z, z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤ bdry_bd * t)
    (hLω_nn : ∀ z n e, 0 ≤ z10_Lω l r k t z n e)
    (hLω_bd : ∀ z n e, z10_Lω l r k t z n e ≤ M)
    (hint_lo : ∀ z σ, (∀ x, x ∉ boxSet l r z → σ x = x) → (t / 2) ^ d / (d.factorial : ℝ) ≤ edgeWt l (intEdges l r z) t σ)
    (F : Perm (Tor l) → ℝ) (hF : ∀ π, |F π| ≤ 1) :
    |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) -
      c * av l β 0 F| < ε := by
  have hZpos : 0 < tot l β (wt 0) := tot_pos hβ.le
  -- Bound E_ω[(avg_z z10_Lω l r k t z - c)^2] < δ^2!
  let Lbar : Perm (Tor l) → (∀ n, (Fin n → Edge l) → ℝ) := fun _ n e =>
    (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Lω l r k t z n e
  have hLbar_bd : ∀ π₀ n e, |Lbar π₀ n e| ≤ M := fun _ n e => by
    dsimp only [Lbar]; rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hLω_nn _ _ _))]
    calc (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Lω l r k t z n e
        ≤ (Vol l : ℝ)⁻¹ * ∑ _z : Tor l, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hLω_bd z n e) (by positivity)
      _ = M := by
          rw [Finset.sum_const, Finset.card_univ, card_tor, nsmul_eq_mul]
          exact inv_mul_cancel_left₀ (by exact_mod_cast (vol_pos l).ne') M
  have hE1 : ∀ z, c - δ ^ 2 / 4 ≤ z10_Eω l β t (fun _ n e => z10_Lω l r k t z n e) := fun z =>
    z10_E1_lem hβ ht_pos hβt_nn hr_le hk_le_card ht2_lt (by positivity) hj1' hww_eq_edgeWt hEω_bad_le
      (fun z' σ hs => lt_of_lt_of_le (by positivity) (hint_lo z' σ hs)) z
  have hE1_bar : c - δ ^ 2 / 4 ≤ z10_Eω l β t Lbar := by
    have hlin : z10_Eω l β t Lbar = (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Eω l β t (fun _ n e => z10_Lω l r k t z n e) := by
      rw [show Lbar = fun π₀ n e => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Lω l r k t z n e from rfl, z10_Eω_smul]
      congr 1
      have hsum_fn : ∀ (S : Finset (Tor l)),
          z10_Eω l β t (fun _ n e => ∑ z ∈ S, z10_Lω l r k t z n e) = ∑ z ∈ S, z10_Eω l β t (fun _ n e => z10_Lω l r k t z n e) := by
        intro S; induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          dsimp only [z10_Eω]; simp
        | @insert a S ha ih =>
          have h := (z10_Eω_linear (l := l) (β := β) ht_pos (fun _ n e => z10_Lω l r k t a n e) (fun _ n e => ∑ z ∈ S, z10_Lω l r k t z n e)
            M ((S.card : ℝ) * M)
            (fun _ n e => by rw [abs_of_nonneg (hLω_nn a n e)]; exact hLω_bd a n e)
            (fun _ n e => by
              rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => hLω_nn z n e)]
              calc _ ≤ ∑ _z ∈ S, M := Finset.sum_le_sum fun z _ => hLω_bd z n e
                _ = (S.card : ℝ) * M := by simp)).1
          simp_rw [Finset.sum_insert ha]; rw [h, ih]
      exact hsum_fn univ
    rw [hlin]
    calc c - δ ^ 2 / 4
        = (Vol l : ℝ)⁻¹ * ∑ _z : Tor l, (c - δ ^ 2 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, card_tor, nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast (vol_pos l).ne')]
      _ ≤ (Vol l : ℝ)⁻¹ * ∑ z : Tor l, z10_Eω l β t (fun _ n e => z10_Lω l r k t z n e) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hE1 z) (by positivity)
  have hEω_sum_fin : ∀ (S : Finset (Tor l × Tor l))
      (G : Tor l × Tor l → Perm (Tor l) → ∀ n, (Fin n → Edge l) → ℝ) (B : ℝ),
      (∀ p ∈ S, ∀ π₀ n e, |G p π₀ n e| ≤ B) →
      z10_Eω l β t (fun π₀ n e => ∑ p ∈ S, G p π₀ n e) = ∑ p ∈ S, z10_Eω l β t (G p) := by
    intro S G B hG; induction S using Finset.induction_on with
    | empty => dsimp only [z10_Eω]; simp
    | @insert a S ha ih =>
      have h := (z10_Eω_linear (l := l) (β := β) ht_pos (G a) (fun π₀ n e => ∑ p ∈ S, G p π₀ n e)
        B ((S.card : ℝ) * B)
        (fun π₀ n e => hG a (mem_insert_self a S) π₀ n e)
        (fun π₀ n e => (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun p hp => hG p (mem_insert_of_mem hp) π₀ n e).trans_eq
            (by simp))).1
      simp_rw [Finset.sum_insert ha]
      rw [h, ih fun p hp => hG p (mem_insert_of_mem hp)]
  have hE2_pair_disj : ∀ z₁ z₂ : Tor l, Disjoint (boxSet l r z₁) (boxSet l r z₂) →
      z10_Eω l β t (fun _ n e => z10_Lω l r k t z₁ n e * z10_Lω l r k t z₂ n e) ≤ c ^ 2 + 3 * δ ^ 2 / 16 := fun z₁ z₂ hdisj =>
    z10_E2_pair_lem hβ ht_pos hβt_nn hr_le hk_le_card ht2_lt (by positivity) hj2' hww_eq_edgeWt hEω_bad_le
      (fun z' σ hs => lt_of_lt_of_le (by positivity) (hint_lo z' σ hs)) z₁ z₂ hdisj
  have hE2_bar : z10_Eω l β t (fun π₀ n e => Lbar π₀ n e ^ 2) ≤ c ^ 2 + δ ^ 2 / 4 := by
    have hsq_eq : (fun π₀ n e => Lbar π₀ n e ^ 2) =
        fun π₀ n e => (Vol l : ℝ)⁻¹ ^ 2 * ∑ p : Tor l × Tor l, z10_Lω l r k t p.1 n e * z10_Lω l r k t p.2 n e := by
      funext π₀ n e; dsimp only [Lbar]
      rw [mul_pow, sq (∑ z : Tor l, z10_Lω l r k t z n e), Finset.sum_mul]
      simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
    rw [hsq_eq, z10_Eω_smul, hEω_sum_fin univ (fun p _ n e => z10_Lω l r k t p.1 n e * z10_Lω l r k t p.2 n e) (M ^ 2)
      (fun p _ _ n e => by
        rw [abs_of_nonneg (mul_nonneg (hLω_nn _ _ _) (hLω_nn _ _ _)), sq]
        exact mul_le_mul (hLω_bd _ _ _) (hLω_bd _ _ _) (hLω_nn _ _ _) hM_pos.le)]
    have hcard_ov : ∀ z₁ : Tor l,
        (univ.filter fun z₂ : Tor l => ¬Disjoint (boxSet l r z₁) (boxSet l r z₂)).card ≤ (2 * r + 1) ^ 3 := by
      intro z₁
      let boxD : Finset (Tor l) := univ.image fun w : (Fin 3 → Fin (2 * r + 1)) =>
        fun i : Fin 3 => z₁ i + ((w i).val : ZMod (l + 3)) - (r : ZMod (l + 3))
      have hsub : (univ.filter fun z₂ : Tor l => ¬Disjoint (boxSet l r z₁) (boxSet l r z₂)) ⊆ boxD := by
        intro z₂ hz₂
        have hnd := (mem_filter.mp hz₂).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨u, hu1, hu2⟩ := hnd
        obtain ⟨x, _, hx⟩ := mem_image.mp hu1
        obtain ⟨y, _, hy⟩ := mem_image.mp hu2
        refine mem_image.mpr ⟨fun i => ⟨(x i).val + r - (y i).val, by
          have := (x i).isLt; have := (y i).isLt; omega⟩, mem_univ _, funext fun i => ?_⟩
        have hxi := congrFun hx i; have hyi := congrFun hy i
        simp only [boxEmbed] at hxi hyi
        have hnat : ((x i).val + r - (y i).val : ℕ) + (y i).val = (x i).val + r := by
          have := (y i).isLt; omega
        have hcast : (((x i).val + r - (y i).val : ℕ) : ZMod (l + 3)) + ((y i).val : ZMod (l + 3)) =
            ((x i).val : ZMod (l + 3)) + (r : ZMod (l + 3)) := by
          have hc := congrArg (Nat.cast (R := ZMod (l + 3))) hnat
          push_cast at hc; exact hc
        linear_combination hxi - hyi + hcast
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
        simp [Fintype.card_fin]))
    have hsum_bd : ∑ p : Tor l × Tor l, z10_Eω l β t (fun _ n e => z10_Lω l r k t p.1 n e * z10_Lω l r k t p.2 n e) ≤
        (Vol l : ℝ) ^ 2 * (c ^ 2 + 3 * δ ^ 2 / 16) +
        (Vol l : ℝ) * overlap_c * M ^ 2 := by
      rw [Fintype.sum_prod_type]
      calc ∑ z₁ : Tor l, ∑ z₂ : Tor l, z10_Eω l β t (fun _ n e => z10_Lω l r k t z₁ n e * z10_Lω l r k t z₂ n e)
          ≤ ∑ z₁ : Tor l, ∑ z₂ : Tor l,
              ((c ^ 2 + 3 * δ ^ 2 / 16) +
               if ¬Disjoint (boxSet l r z₁) (boxSet l r z₂) then M ^ 2 else 0) :=
            Finset.sum_le_sum fun z₁ _ => Finset.sum_le_sum fun z₂ _ => by
              by_cases hd : Disjoint (boxSet l r z₁) (boxSet l r z₂)
              · simp only [hd, not_true_eq_false, ite_false, add_zero]
                exact hE2_pair_disj z₁ z₂ hd
              · simp only [hd, not_false_eq_true, ite_true]
                have hb := z10_Eω_abs_le hβ ht_pos hβt_nn (fun _ n e => z10_Lω l r k t z₁ n e * z10_Lω l r k t z₂ n e) (fun _ _ _ => M ^ 2)
                  (M ^ 2) (M ^ 2)
                  (fun _ n e => by
                    rw [abs_of_nonneg (mul_nonneg (hLω_nn _ _ _) (hLω_nn _ _ _)), sq]
                    exact mul_le_mul (hLω_bd _ _ _) (hLω_bd _ _ _) (hLω_nn _ _ _) hM_pos.le)
                  (fun _ _ _ => (abs_of_nonneg (sq_nonneg M)).le)
                  (fun _ n e => by
                    rw [abs_of_nonneg (mul_nonneg (hLω_nn _ _ _) (hLω_nn _ _ _)), sq]
                    exact mul_le_mul (hLω_bd _ _ _) (hLω_bd _ _ _) (hLω_nn _ _ _) hM_pos.le)
                have hE1_one : z10_Eω l β t (fun _ _ _ => (1 : ℝ)) = 1 := by
                  have := z10_Eω_of_perm (t := t) hww_eq_edgeWt (fun _ => (1 : ℝ)); rwa [av_eq_sum_prob, show (∑ σ : Perm (Tor l), prob l β σ * 1) = 1 by simp [prob_sum_one hβ.le]] at this
                rw [show (fun (_ : Perm (Tor l)) (_ : ℕ) (_ : Fin _ → Edge l) => M ^ 2) =
                  fun _ _ _ => M ^ 2 * 1 by funext _ _ _; ring, z10_Eω_smul, hE1_one, mul_one] at hb
                have := (le_abs_self _).trans hb
                linarith [show 0 ≤ c ^ 2 + 3 * δ ^ 2 / 16 by positivity]
        _ = (Vol l : ℝ) ^ 2 * (c ^ 2 + 3 * δ ^ 2 / 16) +
              ∑ z₁ : Tor l, ((univ.filter fun z₂ : Tor l => ¬Disjoint (boxSet l r z₁) (boxSet l r z₂)).card : ℝ) * M ^ 2 := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, card_tor, nsmul_eq_mul,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ (Vol l : ℝ) ^ 2 * (c ^ 2 + 3 * δ ^ 2 / 16) + (Vol l : ℝ) * overlap_c * M ^ 2 := by
            refine add_le_add le_rfl ?_
            calc ∑ z₁ : Tor l, ((univ.filter fun z₂ : Tor l => ¬Disjoint (boxSet l r z₁) (boxSet l r z₂)).card : ℝ) * M ^ 2
                ≤ ∑ _z₁ : Tor l, overlap_c * M ^ 2 := Finset.sum_le_sum fun z₁ _ =>
                  mul_le_mul_of_nonneg_right (by rw [hoc_eq]; exact_mod_cast hcard_ov z₁) (sq_nonneg M)
              _ = (Vol l : ℝ) * overlap_c * M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, card_tor, nsmul_eq_mul]; ring
    have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
    have hov_bd : overlap_c / (Vol l : ℝ) * M ^ 2 < δ ^ 2 / 16 := by
      have hM2 : M ^ 2 = 4 * ((d.factorial : ℝ) * (2 / t) ^ d) ^ 2 := by rw [hM_eq]; ring
      rw [hM2]; linarith [hov_lt]
    calc (Vol l : ℝ)⁻¹ ^ 2 * ∑ p : Tor l × Tor l, z10_Eω l β t (fun _ n e => z10_Lω l r k t p.1 n e * z10_Lω l r k t p.2 n e)
        ≤ (Vol l : ℝ)⁻¹ ^ 2 * ((Vol l : ℝ) ^ 2 * (c ^ 2 + 3 * δ ^ 2 / 16) + (Vol l : ℝ) * overlap_c * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)
      _ = (c ^ 2 + 3 * δ ^ 2 / 16) + overlap_c / (Vol l : ℝ) * M ^ 2 := by field_simp
      _ ≤ c ^ 2 + δ ^ 2 / 4 := by linarith
  -- Variance bound: z10_Eω l β t[(Lbar - c)^2] < δ^2
  have hE1_one : z10_Eω l β t (fun _ _ _ => (1 : ℝ)) = 1 := by
    have := z10_Eω_of_perm (t := t) hww_eq_edgeWt (fun _ => (1 : ℝ)); rwa [av_eq_sum_prob, show (∑ σ : Perm (Tor l), prob l β σ * 1) = 1 by simp [prob_sum_one hβ.le]] at this
  have hvar : z10_Eω l β t (fun π₀ n e => (Lbar π₀ n e - c) ^ 2) < δ ^ 2 := by
    have hexp : (fun π₀ n e => (Lbar π₀ n e - c) ^ 2) =
        fun π₀ n e => (Lbar π₀ n e ^ 2 - 2 * c * Lbar π₀ n e) + c ^ 2 * 1 := by
      funext π₀ n e; ring
    rw [hexp, (z10_Eω_linear (l := l) (β := β) ht_pos _ _ (M ^ 2 + 2 * c * M) (c ^ 2)
      (fun π₀ n e => by
        have h1 := hLbar_bd π₀ n e
        have h2 : |Lbar π₀ n e ^ 2| ≤ M ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 : |2 * c * Lbar π₀ n e| ≤ 2 * c * M := by
          rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        exact (abs_sub _ _).trans (add_le_add h2 h3))
      (fun _ _ _ => by rw [mul_one, abs_of_nonneg (sq_nonneg c)])).1,
      (z10_Eω_linear (l := l) (β := β) ht_pos _ _ (M ^ 2) (2 * c * M)
        (fun π₀ n e => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hLbar_bd π₀ n e) 2)
        (fun π₀ n e => by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hLbar_bd π₀ n e) (by positivity))).2,
      z10_Eω_smul (2 * c), z10_Eω_smul (c ^ 2), hE1_one, mul_one]
    nlinarith [hE2_bar, hE1_bar, hc0, hc1, sq_pos_of_pos hδ_pos]
  have hcs_F := z10_cs_F_lem hβ ht_pos hβt_nn hδ_pos hc0 hM_pos Lbar hLbar_bd hE1_one hvar F hF
  have hbd_avg := z10_bd_avg_lem hβ ht_pos hβt_nn hr_le hk_le_card hM_pos hww_eq_edgeWt hEω_bad_le
    hLω_nn hLω_bd (fun z σ hs => lt_of_lt_of_le (by positivity) (hint_lo z σ hs)) F hF
  have hsub_c : z10_Eω l β t (fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀)) - c * av l β 0 F =
      z10_Eω l β t (fun π₀ n e => (Lbar π₀ n e - c) * F ((net e).trans π₀)) := by
    rw [← z10_Eω_of_perm hww_eq_edgeWt F, ← z10_Eω_smul]
    rw [show (fun π₀ n e => (Lbar π₀ n e - c) * F ((net e).trans π₀)) =
      fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀) - c * F ((net e).trans π₀) by
        funext _ _ _; ring]
    exact ((z10_Eω_linear (l := l) (β := β) ht_pos _ _ M c
      (fun π₀ n e => by
        rw [abs_mul]
        calc |Lbar π₀ n e| * |F _| ≤ M * 1 := mul_le_mul (hLbar_bd π₀ n e) (hF _) (abs_nonneg _) hM_pos.le
          _ = M := mul_one M)
      (fun _ _ _ => by
        rw [abs_mul, abs_of_nonneg hc0]
        calc c * |F _| ≤ c * 1 := mul_le_mul_of_nonneg_left (hF _) hc0
          _ = c := mul_one c)).2).symm
  have hsmall_lin : (2 : ℝ) ^ k * (bdry_bd * t) < δ / 2 := by
    have h1 := ht1_lt.trans_le (min_le_right _ _)
    have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ k * (bdry_bd + 1))).mp h1
    nlinarith [ht_pos, hbdry_nn]
  have htri : |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) - c * av l β 0 F| ≤
      |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) -
        z10_Eω l β t (fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀))| +
      |z10_Eω l β t (fun π₀ n e => Lbar π₀ n e * F ((net e).trans π₀)) - c * av l β 0 F| :=
    abs_sub_le _ _ _
  rw [hsub_c] at htri
  linarith


private lemma z10_Wgood_eq_lem {l r : ℕ} {β t : ℝ} (ht_pos : 0 < t)
    (z : Tor l) (π : Perm (Tor l)) :
    (∑ π₀ : Perm (Tor l), ∑ σ : Perm (Tor l),
      if π₀.trans σ = π then
        (∑ τ₀ : Perm (Tor l), ∑ τ₁ : Perm (Tor l),
          if τ₀.trans τ₁ = π₀ then edgeWt l univ (β - t) τ₀ * edgeWt l (extEdges l r z) t τ₁ else 0) *
          edgeWt l (intEdges l r z) t σ
      else 0) =
    ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₀.trans τ₂ = π then edgeWt l univ (β - t) τ₀ * edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ else 0 := by
  let preW := edgeWt l univ (β - t)
  let intW := edgeWt l (intEdges l r z) t
  let extW := edgeWt l (extEdges l r z) t
  let noBdryW := edgeWt l (intEdges l r z ∪ extEdges l r z) t
  have hint_nn : ∀ σ, 0 ≤ intW σ := fun σ => edgeWt_nonneg _ ht_pos.le σ
  have hext_nn : ∀ σ, 0 ≤ extW σ := fun σ => edgeWt_nonneg _ ht_pos.le σ
  have hsupp_int : ∀ (σ : Perm (Tor l)), 0 < intW σ → ∀ x, x ∉ boxSet l r z → σ x = x :=
    fun σ hp x hx => z10_supp_int z σ hp x hx
  have hsupp_ext : ∀ (σ : Perm (Tor l)), 0 < extW σ → ∀ x, x ∈ boxSet l r z → σ x = x :=
    fun σ hp x hx => z10_supp_ext z σ hp x hx
  have hcomm_ie : ∀ a ∈ intEdges l r z, ∀ b ∈ extEdges l r z, Commute (edgeSwap a) (edgeSwap b) :=
    fun _ ha _ hb => z10_comm_ie z ha hb
  have hdisj_ie : Disjoint (intEdges l r z) (extEdges l r z) := z10_disj_ie z
  simp_rw [edgeWt_union_comm hdisj_ie hcomm_ie t]
  -- Reassociate (τ₀ · τ₁) · σ = τ₀ · (τ₁ · σ)
  calc ∑ π₀, ∑ σ, (if π₀.trans σ = π then (∑ τ₀, ∑ τ₁, if τ₀.trans τ₁ = π₀ then preW τ₀ * extW τ₁ else 0) * intW σ else 0)
      = ∑ τ₀, ∑ τ₁, ∑ σ, if τ₀.trans (τ₁.trans σ) = π then preW τ₀ * (extW τ₁ * intW σ) else 0 := by
        trans ∑ π₀, ∑ σ, ∑ τ₀, ∑ τ₁, if τ₀.trans τ₁ = π₀ ∧ π₀.trans σ = π then preW τ₀ * extW τ₁ * intW σ else 0
        · refine Finset.sum_congr rfl fun π₀ _ => Finset.sum_congr rfl fun σ _ => ?_
          by_cases h : π₀.trans σ = π
          · simp only [h, ite_true, and_true, Finset.sum_mul]
            exact Finset.sum_congr rfl fun τ₀ _ => Finset.sum_congr rfl fun τ₁ _ => by split_ifs <;> ring
          · simp [h]
        · trans ∑ τ₀, ∑ τ₁, ∑ σ, ∑ π₀, if τ₀.trans τ₁ = π₀ ∧ π₀.trans σ = π then preW τ₀ * extW τ₁ * intW σ else 0
          · conv_lhs => arg 2; ext π₀; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext π₀; arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext τ₀; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext τ₀; arg 2; ext π₀; rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun τ₀ _ => Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_eq_single (τ₀.trans τ₁) (fun π₀ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
            have ha : (τ₀.trans τ₁).trans σ = τ₀.trans (τ₁.trans σ) := rfl
            simp [ha, mul_assoc]
    _ = ∑ τ₀, ∑ τ₂, if τ₀.trans τ₂ = π then preW τ₀ * ∑ σ, ∑ τ₁, if σ.trans τ₁ = τ₂ then intW σ * extW τ₁ else 0 else 0 := by
        refine Finset.sum_congr rfl fun τ₀ _ => ?_
        have hswap_st : ∀ (τ₁ σ : Perm (Tor l)),
            (if τ₀.trans (τ₁.trans σ) = π then preW τ₀ * (extW τ₁ * intW σ) else 0) =
            (if τ₀.trans (σ.trans τ₁) = π then preW τ₀ * (intW σ * extW τ₁) else 0) := by
          intro τ₁ σ
          by_cases h1 : extW τ₁ = 0
          · simp [h1]
          · by_cases h2 : intW σ = 0
            · simp [h2]
            · have h1p : 0 < extW τ₁ := lt_of_le_of_ne (hext_nn τ₁) (Ne.symm h1)
              have h2p : 0 < intW σ := lt_of_le_of_ne (hint_nn σ) (Ne.symm h2)
              have hcm : τ₁.trans σ = σ.trans τ₁ := by
                apply Equiv.ext; intro x; by_cases hx : x ∈ boxSet l r z
                · have hs := hsupp_ext τ₁ h1p
                  have hσx : σ x ∈ boxSet l r z := by
                    by_contra hnot
                    have he : σ x = x := σ.injective (hsupp_int σ h2p (σ x) hnot)
                    exact hnot (he.symm ▸ hx)
                  simp [Equiv.trans_apply, hs x hx, hs (σ x) hσx]
                · have hs := hsupp_int σ h2p
                  have hτx : τ₁ x ∉ boxSet l r z := by
                    intro hm
                    have he : τ₁ x = x := τ₁.injective (hsupp_ext τ₁ h1p (τ₁ x) hm)
                    exact hx (he ▸ hm)
                  simp [Equiv.trans_apply, hs x hx, hs (τ₁ x) hτx]
              rw [hcm, mul_comm (extW τ₁)]
        trans ∑ σ, ∑ τ₁, if τ₀.trans (σ.trans τ₁) = π then preW τ₀ * (intW σ * extW τ₁) else 0
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ₁ _ => hswap_st τ₁ σ
        · trans ∑ σ, ∑ τ₁, ∑ τ₂, if τ₀.trans τ₂ = π ∧ σ.trans τ₁ = τ₂ then preW τ₀ * (intW σ * extW τ₁) else 0
          · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ₁ _ => ?_
            rw [Finset.sum_eq_single (σ.trans τ₁) (fun τ₂ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
            simp
          · conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ₂ _ => ?_
            by_cases h : τ₀.trans τ₂ = π
            · simp only [h, ite_true, true_and, Finset.mul_sum]
              exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ₁ _ => by split_ifs <;> ring
            · simp [h]

private lemma z10_Eω_bad_le_lem {l r : ℕ} {β t bdry_bd : ℝ}
    (hβ : 0 < β) (_ht_pos : 0 < t)
    (hww_eq_edgeWt : ∀ π, ww l β π = edgeWt l univ β π)
    (hdiff_τ_lem : ∀ (z : Tor l) (τ₂ : Perm (Tor l)),
      edgeWt l univ t τ₂ - edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ =
      ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
        ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
          if net e = τ₂ then (1 : ℝ) else 0)
    (hsm_b_lem : ∀ (z : Tor l) (τ₂ : Perm (Tor l)),
      Summable (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
        ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
          if net e = τ₂ then (1 : ℝ) else 0))
    (hnumCyc_comm : ∀ a b : Perm (Tor l), numCyc (a.trans b) = numCyc (b.trans a))
    (Wgood : Tor l → Perm (Tor l) → ℝ)
    (hWgood_eq : ∀ z π, Wgood z π = ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₀.trans τ₂ = π then edgeWt l univ (β - t) τ₀ * edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ else 0)
    (hWbad_sum : ∀ z, ∑ π : Perm (Tor l), (ww l β π - Wgood z π) * (2 : ℝ) ^ numCyc π ≤ bdry_bd * t * tot l β (wt 0))
    (z : Tor l) :
    z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤ bdry_bd * t := by
  dsimp only [z10_Eω]
  have hrew : ∑ π₀, edgeWt l univ (β - t) π₀ * ∑' n, (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e : Fin n → Edge l, (if ∀ i, e i ∉ bdryEdges l r z then (0 : ℝ) else 1) * (2 : ℝ) ^ numCyc ((net e).trans π₀) =
      ∑ π : Perm (Tor l), (ww l β π - Wgood z π) * (2 : ℝ) ^ numCyc π := by
    have hsub_eq : ∀ π₀, ∑' n, (t / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → Edge l, (if ∀ i, e i ∉ bdryEdges l r z then (0 : ℝ) else 1) * (2 : ℝ) ^ numCyc ((net e).trans π₀) =
        ∑ τ₂ : Perm (Tor l), (edgeWt l univ t τ₂ - edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂) * (2 : ℝ) ^ numCyc (π₀.trans τ₂) := by
      intro π₀; simp_rw [hdiff_τ_lem z, ← tsum_mul_right]
      rw [← Summable.tsum_finsetSum fun τ₂ _ => (hsm_b_lem z τ₂).mul_right _]
      refine tsum_congr fun n => ?_
      trans (t / 2) ^ n / (n.factorial : ℝ) * ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
          (2 : ℝ) ^ numCyc ((net e).trans π₀)
      · congr 1; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => by
          by_cases h : ∃ i, e i ∈ bdryEdges l r z
          · have hn : ¬∀ i, e i ∉ bdryEdges l r z := by obtain ⟨i, hi⟩ := h; exact fun ha => ha i hi
            simp [h, hn]
          · have ha : ∀ i, e i ∉ bdryEdges l r z := fun i hi => h ⟨i, hi⟩
            simp [ha]
      · trans (t / 2) ^ n / (n.factorial : ℝ) * ∑ τ₂ : Perm (Tor l),
            (∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
              if net e = τ₂ then (1 : ℝ) else 0) * (2 : ℝ) ^ numCyc (π₀.trans τ₂)
        · congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_eq_single (net e) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
          simp [hnumCyc_comm]
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hww_c : ∀ π, ww l β π = ∑ π₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        if π₀.trans τ₂ = π then edgeWt l univ (β - t) π₀ * edgeWt l univ t τ₂ else 0 := fun π => by
      rw [hww_eq_edgeWt π]
      have hconv := edgeWt_conv (l := l) univ (β - t) t π
      rw [show (β - t) + t = β by ring] at hconv
      exact hconv
    simp_rw [hsub_eq, hWgood_eq, hww_c]
    symm
    trans ∑ π : Perm (Tor l), ∑ π₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
        ((if π₀.trans τ₂ = π then edgeWt l univ (β - t) π₀ * edgeWt l univ t τ₂ else 0) -
         (if π₀.trans τ₂ = π then edgeWt l univ (β - t) π₀ * edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ else 0)) * (2 : ℝ) ^ numCyc π
    · refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π₀ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ₂ _ => ?_
      rw [Finset.sum_eq_single (π₀.trans τ₂) (fun _ _ hne => by simp [hne.symm]) (fun hn => (hn (mem_univ _)).elim)]
      simp; ring
  rw [hrew, inv_mul_le_iff₀ (tot_pos hβ.le)]; linarith [hWbad_sum z]

private lemma z10_diff_tau_lem {l r : ℕ} {t : ℝ} (z : Tor l) (τ₂ : Perm (Tor l)) :
    edgeWt l univ t τ₂ - edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ =
    ∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
        if net e = τ₂ then (1 : ℝ) else 0 := by
  unfold edgeWt
  set NB := intEdges l r z ∪ extEdges l r z
  rw [← (edgeWt_summable l univ t τ₂).tsum_sub (edgeWt_summable l NB t τ₂)]
  refine tsum_congr fun n => ?_; rw [← mul_sub]; congr 1
  let eU : (Fin n → (univ : Finset (Edge l))) ≃ (Fin n → Edge l) :=
    { toFun := fun f i => (f i).1, invFun := fun f i => ⟨f i, mem_univ _⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hnb_eq : (∑ e : Fin n → NB, if net (fun i => (e i).1) = τ₂ then (1 : ℝ) else 0) =
      ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∀ i, e i ∈ NB),
        if net e = τ₂ then (1 : ℝ) else 0 :=
    Finset.sum_bij (fun e _ => fun i => (e i).1)
      (fun e _ => mem_filter.mpr ⟨mem_univ _, fun i => (e i).2⟩)
      (fun _ _ _ _ h => funext fun i => Subtype.ext (congrFun h i))
      (fun e he => ⟨fun i => ⟨e i, (mem_filter.mp he).2 i⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have heq_u : (∑ e : Fin n → (univ : Finset (Edge l)), if net (fun i => (e i).1) = τ₂ then (1 : ℝ) else 0) =
      ∑ e : Fin n → Edge l, if net e = τ₂ then (1 : ℝ) else 0 :=
    eU.sum_comp (fun e : Fin n → Edge l => if net e = τ₂ then (1 : ℝ) else 0)
  rw [heq_u, hnb_eq]
  have hcomp : (univ.filter fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z) =
      univ \ (univ.filter fun e : Fin n → Edge l => ∀ i, e i ∈ NB) := by
    ext e; simp [bdryEdges, NB]
  rw [hcomp, ← Finset.sum_sdiff (Finset.subset_univ _)]; ring

private lemma z10_sm_b_lem {l r : ℕ} {t : ℝ} (ht_pos : 0 < t) (z : Tor l) (τ₂ : Perm (Tor l)) :
    Summable (fun n : ℕ => (t / 2) ^ n / (n.factorial : ℝ) *
      ∑ e ∈ univ.filter (fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z),
        if net e = τ₂ then (1 : ℝ) else 0) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    (fun n => mul_le_mul_of_nonneg_left (by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
        (univ.filter fun e : Fin n → Edge l => ∃ i, e i ∈ bdryEdges l r z))
        (f := fun e : Fin n → Edge l => if net e = τ₂ then (1 : ℝ) else 0)
        (fun _ _ _ => by split_ifs <;> norm_num)
      let eU : (Fin n → Edge l) ≃ (Fin n → (univ : Finset (Edge l))) :=
        { toFun := fun f i => ⟨f i, mem_univ _⟩, invFun := fun f i => (f i).1,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rwa [← eU.symm.sum_comp] at h1) (by positivity))
    (edgeWt_summable l univ t τ₂)

private lemma z10_ht_lim {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun j : ℕ => min (β / 2) (1 / Real.log ((Vol (2 * j + 1) : ℝ) + 2)))
      atTop (nhds 0) := by
  have hV : Tendsto (fun j : ℕ => (Vol (2 * j + 1) : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp
      (StrictMono.tendsto_atTop fun a b hab => by
        unfold Vol; exact Nat.pow_lt_pow_left (by omega) (by norm_num)))
  have hlog := Real.tendsto_log_atTop.comp hV
  have hinv : Tendsto (fun j : ℕ => 1 / Real.log ((Vol (2 * j + 1) : ℝ) + 2)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun j => le_min (by positivity) (div_nonneg (by norm_num) (Real.log_nonneg (by
      have : (0 : ℝ) ≤ Vol (2 * j + 1) := Nat.cast_nonneg _; linarith))))
    (fun j => min_le_right _ _)

private lemma z10_Lω_bd_lem {l r k d : ℕ} {t M : ℝ}
    (ht_pos : 0 < t) (hr_le : r ≤ l + 2) (hk_le_card : k ≤ (r + 1) ^ 3)
    (hM_eq : M = 2 * (d.factorial : ℝ) * (2 / t) ^ d) (hM_pos : 0 < M)
    (hint_hi : ∀ z σ, edgeWt l (intEdges l r z) t σ ≤ 2)
    (hint_lo : ∀ z σ, (∀ x, x ∉ boxSet l r z → σ x = x) → (t / 2) ^ d / (d.factorial : ℝ) ≤ edgeWt l (intEdges l r z) t σ)
    (z : Tor l) (n : ℕ) (e : Fin n → Edge l) :
    z10_Lω l r k t z n e ≤ M := by
  dsimp only [z10_Lω]; split_ifs
  · have hcard_pos : 0 < (injTuples k (boxSet l r z)).card := by
      rw [card_injTuples, card_boxSet hr_le]; exact Nat.descFactorial_pos.mpr hk_le_card
    have hlo := hint_lo z (z10_restrictBox (r := r) z (net e)) (z10_restrictBox_supp z (net e))
    have hlo_pos : 0 < (t / 2) ^ d / (d.factorial : ℝ) := by positivity
    have hrat : ∀ σ, edgeWt l (intEdges l r z) t σ / edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z (net e)) ≤ M := fun σ => by
      calc edgeWt l (intEdges l r z) t σ / edgeWt l (intEdges l r z) t (z10_restrictBox (r := r) z (net e))
          ≤ 2 / ((t / 2) ^ d / (d.factorial : ℝ)) :=
            div_le_div₀ (by norm_num) (hint_hi z σ) hlo_pos hlo
        _ = M := by
            rw [hM_eq, div_eq_mul_inv, inv_div, div_pow, div_pow]; field_simp
    calc _ ≤ ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
          ∑ _f ∈ (injTuples k (boxSet l r z)).attach, (k.factorial : ℝ)⁻¹ *
            ∑ _τ : Perm (Fin k), M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hrat _) (by positivity))
            (by positivity)
      _ = M := by
          simp only [Finset.sum_const, Finset.card_attach, card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          have h1 : ((injTuples k (boxSet l r z)).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
          have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp
  · exact hM_pos.le

private lemma z10_ww_eq_edgeWt {l : ℕ} {β : ℝ} (π : Perm (Tor l)) :
    ww l β π = edgeWt l univ β π := by
  unfold ww edgeWt
  refine tsum_congr fun n => congrArg _ ?_
  let eU : (Fin n → Edge l) ≃ (Fin n → (univ : Finset (Edge l))) :=
    { toFun := fun f i => ⟨f i, mem_univ _⟩, invFun := fun f i => (f i).1,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact (eU.symm.sum_comp (fun e : Fin n → Edge l => if net e = π then (1 : ℝ) else 0)).symm

private lemma z10_noBdry_le {l r : ℕ} {t : ℝ} (ht_pos : 0 < t) (z : Tor l) (π : Perm (Tor l)) :
    edgeWt l (intEdges l r z ∪ extEdges l r z) t π ≤ edgeWt l univ t π := by
  unfold edgeWt
  refine Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left ?_ (by positivity))
    (edgeWt_summable l _ t π) (edgeWt_summable l univ t π)
  have h1 : (∑ e : Fin n → ↑(intEdges l r z ∪ extEdges l r z), if net (fun i => (e i).1) = π then (1 : ℝ) else 0) =
      ∑ e ∈ univ.filter (fun e : Fin n → (univ : Finset (Edge l)) =>
        ∀ i, (e i).1 ∈ intEdges l r z ∪ extEdges l r z),
        if net (fun i => (e i).1) = π then (1 : ℝ) else 0 :=
    Finset.sum_bij (fun e _ => fun i => (⟨(e i).1, mem_univ _⟩ : (univ : Finset (Edge l))))
      (fun e _ => mem_filter.mpr ⟨mem_univ _, fun i => (e i).2⟩)
      (fun _ _ _ _ h => funext fun i => Subtype.ext (congrArg (fun x : (univ : Finset (Edge l)) => x.1) (congrFun h i)))
      (fun e he => ⟨fun i => ⟨(e i).1, (mem_filter.mp he).2 i⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> norm_num

private lemma z10_int_hi_lem {l r : ℕ} {t : ℝ} (ht_pos : 0 < t) (hr_le : r ≤ l + 2)
    (ht3_lt : t * (3 * ((r + 1 : ℝ) ^ 3)) < 1) (z : Tor l) (σ : Perm (Tor l)) :
    edgeWt l (intEdges l r z) t σ ≤ 2 := by
  have hcard_int_le : (intEdges l r z).card ≤ 3 * (r + 1) ^ 3 := by
    have hsub : intEdges l r z ⊆ (boxSet l r z).product (univ : Finset (Fin 3)) :=
      fun e he => Finset.mem_product.mpr ⟨(mem_filter.mp he).2.1, mem_univ _⟩
    calc (intEdges l r z).card ≤ (boxSet l r z).card * 3 := by
          simpa using Finset.card_le_card hsub
      _ = 3 * (r + 1) ^ 3 := by rw [card_boxSet hr_le z]; ring
  have hle : edgeWt l (intEdges l r z) t σ ≤ ∑ τ : Perm (Tor l), edgeWt l (intEdges l r z) t τ :=
    Finset.single_le_sum (fun τ _ => edgeWt_nonneg _ ht_pos.le τ) (mem_univ σ)
  calc edgeWt l (intEdges l r z) t σ ≤ Real.exp (t * ((intEdges l r z).card : ℝ) / 2) :=
        hle.trans_eq (edgeWt_sum_eq_exp l (intEdges l r z) t)
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by
        have hc : ((intEdges l r z).card : ℝ) ≤ 3 * (r + 1 : ℝ) ^ 3 := by exact_mod_cast hcard_int_le
        nlinarith [ht3_lt])
    _ ≤ 2 := by
        have := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp [Finset.sum_range_succ] at this
        linarith [(abs_le.mp this).2]

private lemma z10_numCyc_comm {l : ℕ} (a b : Perm (Tor l)) : numCyc (a.trans b) = numCyc (b.trans a) := by
  have h := numCyc_conj a (a.trans b)
  convert h.symm using 2; apply Equiv.ext; intro x; simp [Equiv.trans_apply]

private lemma z10_bad_le_all {l r : ℕ} {β t : ℝ}
    (hβ : 0 < β) (ht_pos : 0 < t) (ht_ltβ : t < β) (hβt_nn : 0 ≤ β - t)
    (hr_pos : 1 ≤ r) (hr_le : r ≤ l + 2)
    (ht3_lt : t * (3 * ((r + 1 : ℝ) ^ 3)) < 1)
    (z : Tor l) :
    z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤
      (12 * ((r + 1 : ℝ) ^ 2)) * t := by
  let Wg : Perm (Tor l) → ℝ := fun π =>
    ∑ π₀ : Perm (Tor l), ∑ σ : Perm (Tor l),
      if π₀.trans σ = π then
        (∑ τ₀ : Perm (Tor l), ∑ τ₁ : Perm (Tor l),
          if τ₀.trans τ₁ = π₀ then edgeWt l univ (β - t) τ₀ * edgeWt l (extEdges l r z) t τ₁ else 0) *
          edgeWt l (intEdges l r z) t σ
      else 0
  have hWg_eq : ∀ π, Wg π = ∑ τ₀ : Perm (Tor l), ∑ τ₂ : Perm (Tor l),
      if τ₀.trans τ₂ = π then edgeWt l univ (β - t) τ₀ * edgeWt l (intEdges l r z ∪ extEdges l r z) t τ₂ else 0 :=
    fun π => z10_Wgood_eq_lem ht_pos z π
  have hWg_le : ∀ π, Wg π ≤ ww l β π := fun π => by
    rw [hWg_eq π, z10_ww_eq_edgeWt]
    have hconv := edgeWt_conv (l := l) univ (β - t) t π
    rw [show (β - t) + t = β by ring] at hconv
    rw [hconv]
    exact Finset.sum_le_sum fun τ₀ _ => Finset.sum_le_sum fun τ₂ _ => by
      split_ifs
      · exact mul_le_mul_of_nonneg_left (z10_noBdry_le ht_pos z τ₂) (edgeWt_nonneg univ hβt_nn τ₀)
      · exact le_rfl
  exact z10_Eω_bad_le_lem hβ ht_pos z10_ww_eq_edgeWt z10_diff_tau_lem (z10_sm_b_lem ht_pos) z10_numCyc_comm
    (fun z' π => ∑ π₀ : Perm (Tor l), ∑ σ : Perm (Tor l),
      if π₀.trans σ = π then
        (∑ τ₀ : Perm (Tor l), ∑ τ₁ : Perm (Tor l),
          if τ₀.trans τ₁ = π₀ then edgeWt l univ (β - t) τ₀ * edgeWt l (extEdges l r z') t τ₁ else 0) *
          edgeWt l (intEdges l r z') t σ
      else 0)
    (fun z' π => z10_Wgood_eq_lem ht_pos z' π)
    (fun z' => local_swap_Wbad_sum hβ ht_pos ht_ltβ hr_pos hr_le ht3_lt z' _
      (fun π => z10_Wgood_eq_lem ht_pos z' π) (fun π => by
        rw [z10_Wgood_eq_lem ht_pos z' π, z10_ww_eq_edgeWt]
        have hconv := edgeWt_conv (l := l) univ (β - t) t π
        rw [show (β - t) + t = β by ring] at hconv
        rw [hconv]
        exact Finset.sum_le_sum fun τ₀ _ => Finset.sum_le_sum fun τ₂ _ => by
          split_ifs
          · exact mul_le_mul_of_nonneg_left (z10_noBdry_le ht_pos z' τ₂) (edgeWt_nonneg univ hβt_nn τ₀)
          · exact le_rfl)) z

/-- Local reconnection theorem (Z10): averaging over `k`-site local random permutations inside boxes. -/
theorem local_swap_Z10 {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    (k : ℕ) :
    let c := ((k + 1 : ℕ) : ℝ) * ak k (2 * m)
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ F : Perm (Tor l) → ℝ, (∀ π, |F π| ≤ 1) →
        |av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, swapAvg l r k z F π) -
          c * av l β 0 F| < ε := by
  intro c ε hε
  have hη_le1 : 2 * m ≤ 1 := eta_le_one hβ hm
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (ak_nonneg (by positivity))
  have hc1 : c ≤ 1 := z10_hc1 m hm_pos hη_le1 k
  set δ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_leε : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨r1, hr1⟩ := symBox_L2_one hβ hm hm_pos hsat k ((δ ^ 2 / 8) ^ 2) (by positivity)
  obtain ⟨r2, hr2⟩ := symBox_L2_two hβ hm hm_pos hsat k (δ ^ 2 / 8) (by positivity)
  refine ⟨max (max r1 r2) (max k 1), fun r hr => ?_⟩
  have hr_pos : 1 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr)
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
  have hk_le_card : k ≤ (r + 1) ^ 3 := by
    have : k ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr; nlinarith [sq_nonneg (r + 1)]
  set d : ℕ := 6 * r * (r + 1) ^ 3
  set bdry_bd : ℝ := 12 * ((r + 1 : ℝ) ^ 2)
  set overlap_c : ℝ := ((2 * r + 1 : ℕ) : ℝ) ^ 3
  have ht_lim := z10_ht_lim hβ
  have hov_lim := z10_hov_lim hβ d (by positivity) overlap_c (by positivity)
  have hvol_t : Tendsto (fun j : ℕ => min (β / 2) (1 / Real.log ((Vol (2 * j + 1) : ℝ) + 2)) *
      (3 * ((r + 1 : ℝ) ^ 3))) atTop (nhds 0) := by
    simpa using ht_lim.mul_const (3 * ((r + 1 : ℝ) ^ 3))
  have hev_t1 := (tendsto_order.mp ht_lim).2 (min 1 (δ / (2 * (2 : ℝ) ^ k * (bdry_bd + 1)))) (by positivity)
  have hev_t2 := (tendsto_order.mp ht_lim).2 (δ ^ 2 / (32 * (2 : ℝ) ^ (2 * k) * (bdry_bd + 1))) (by positivity)
  have hev_t3 := (tendsto_order.mp hvol_t).2 1 (by norm_num)
  have hev_ov := (tendsto_order.mp hov_lim).2 (δ ^ 2 / 64) (by positivity)
  obtain ⟨j3, hj3⟩ := eventually_atTop.mp (((hev_t1.and hev_t2).and hev_t3).and hev_ov)
  refine ⟨max (max j1 j2) (max j3 r), fun j hj => ?_⟩
  dsimp only
  set l := 2 * j + 1
  intro F hF
  have hr_le : r ≤ l + 2 := by
    have : r ≤ j := (le_max_right j3 r).trans ((le_max_right (max j1 j2) (max j3 r)).trans hj); omega
  have hj1' := hj1 j (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj)
  have hj2' := hj2 j (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj)
  obtain ⟨⟨⟨ht1_lt, ht2_lt⟩, ht3_lt⟩, hov_lt⟩ := hj3 j (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj)
  set t := min (β / 2) (1 / Real.log ((Vol l : ℝ) + 2))
  have ht_pos : 0 < t := lt_min (by linarith) (div_pos (by norm_num) (Real.log_pos (by
    have : (0 : ℝ) ≤ Vol l := Nat.cast_nonneg _; linarith)))
  have ht_le1 : t ≤ 1 := (ht1_lt.trans_le (min_le_left _ _)).le
  have ht_ltβ : t < β := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hβt_nn : 0 ≤ β - t := by linarith
  have hint_lo : ∀ z σ, (∀ x, x ∉ boxSet l r z → σ x = x) →
      (t / 2) ^ d / (d.factorial : ℝ) ≤ edgeWt l (intEdges l r z) t σ :=
    fun z σ hs => edgeWt_int_lower hr_le z ht_pos ht_le1 σ hs
  have hLω_nn : ∀ z n e, 0 ≤ z10_Lω l r k t z n e := fun z n e => by
    dsimp only [z10_Lω]; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          div_nonneg (edgeWt_nonneg _ ht_pos.le _) (edgeWt_nonneg _ ht_pos.le _)))
    · exact le_rfl
  have hbd_nn : 0 ≤ bdry_bd := by positivity
  have hM_pos : 0 < 2 * (d.factorial : ℝ) * (2 / t) ^ d := by positivity
  have hbad : ∀ z, z10_Eω l β t (fun _ _ e => if ∀ i, e i ∉ bdryEdges l r z then 0 else 1) ≤ bdry_bd * t :=
    fun z => z10_bad_le_all hβ ht_pos ht_ltβ hβt_nn hr_pos hr_le ht3_lt z
  have hLbd : ∀ z n e, z10_Lω l r k t z n e ≤ 2 * (d.factorial : ℝ) * (2 / t) ^ d :=
    fun z n e => z10_Lω_bd_lem ht_pos hr_le hk_le_card rfl hM_pos
      (z10_int_hi_lem ht_pos hr_le ht3_lt) hint_lo z n e
  exact z10_finish_lem (l := l) (r := r) (k := k) (d := d) (β := β) (t := t) (δ := δ) (ε := ε)
    (c := c) (bdry_bd := bdry_bd) (overlap_c := overlap_c) (M := 2 * (d.factorial : ℝ) * (2 / t) ^ d)
    hβ ht_pos hβt_nn hδ_pos hδ_leε hc0 hc1 hr_le hk_le_card hbd_nn rfl rfl hM_pos
    ht1_lt ht2_lt hov_lt hj1' hj2' z10_ww_eq_edgeWt hbad hLω_nn hLbd hint_lo F hF

end LocalSwapZ10b

end FerroODCM
end
