-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.AdicConstants.BoundedMatrices

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open Fintype (card)

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι : σ → Type} [∀ i, Fintype (ι i)] {P Q : Cond E ι}
  {Y Z : ∀ i, Submodule E (ι i → E)} {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) (R : Chart ι)
  {a b p : ∀ i, Matrix (ι i) (ι i) E} {x : Unit → k.M}

theorem ker_le_iff {X} : 𝒜.ker R P ≤ X ↔ ∀ Y, Within Y P → 𝒜.sub R Y ≤ X := iSup₂_le_iff

theorem sub_le_ker (h : Within Y P) : 𝒜.sub R Y ≤ 𝒜.ker R P := (ker_le_iff 𝒜 R).1 le_rfl Y h

theorem on_ker (P) : On R.sites (𝒜.ker R P) := on_iSup fun _ => on_iSup fun _ => on_sub ..

theorem ker_le_top (P) : 𝒜.ker R P ≤ 𝒜.top R := (ker_le_iff ..).2 fun _ _ => sub_le_top ..

theorem ker_mono (h : ∀ x, Moderate x → P x → Q x) : 𝒜.ker R P ≤ 𝒜.ker R Q := (ker_le_iff ..).2 fun _ w => sub_le_ker _ _ (w.mono h)

theorem ker_congr (h : ∀ x, Moderate x → (P x ↔ Q x)) : 𝒜.ker R P = 𝒜.ker R Q :=
  (ker_mono _ _ fun x m => (h x m).1).antisymm (ker_mono _ _ fun x m => (h x m).2)

theorem sub_le_op_ker (b : Bounded a) (w : Within Y (Kills a)) : 𝒜.sub R Y ≤ (𝒜.op R a).ker := by
  obtain ⟨p, h⟩ := exists_isProj Y
  rw [sub_eq _ _ h, ← Lin.Map.image_le_iff, ← range_mul _ _ b (bounded_proj h), op_null _ _ (null_of_forall fun x m => ?_)]; simp
  simpa [Kills] using w _ ((bounded_proj h).moderate m) fun i => (h i).mem _

theorem exists_sub_kills (h : Bounded a) : ∃ Y, Within Y (Kills a) ∧ dim Y = share (Kills a) ∧ 𝒜.sub R Y = 𝒜.top R ⊓ (𝒜.op R a).ker := by
  classical
  obtain ⟨Y, w, e⟩ := (isCond_kills h).exists_dim_eq
  refine ⟨Y, w, e, eq_of_le_of_rk_le (le_inf (sub_le_top ..) (sub_le_op_ker _ _ h w)) (le_of_forall_pos_le_add fun ε pos => ?_)⟩
  obtain ⟨Z, p, b, proj, bdd, one, l⟩ := exists_outer (lt_add_of_pos_right (share (Kills a)) pos)
  have : 𝒜.top R ⊓ (𝒜.op R a).ker ≤ 𝒜.sub R Z := fun x ⟨t, z⟩ => by
    rw [sub_eq _ _ proj]; refine Lin.Map.mem_image.2 ⟨x, trivial, ?_⟩
    simpa [← one, op_add _ _ (bounded_proj proj) (bdd.mul h), op_mul _ _ bdd h, Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 z)] using op_one 𝒜 R t
  grw [this, rk_sub, rk_sub, e]; nlinarith [rk_nonneg (𝒜.top R), rk_le_one (𝒜.top R)]

theorem ker_kills (h : Bounded a) : 𝒜.ker R (Kills a) = 𝒜.top R ⊓ (𝒜.op R a).ker :=
  let ⟨_, w, _, e⟩ := exists_sub_kills 𝒜 R h
  le_antisymm (le_inf (ker_le_top ..) ((ker_le_iff ..).2 fun _ => sub_le_op_ker _ _ h)) (e ▸ sub_le_ker _ _ w)

theorem exists_sub_ker (h : IsCond P) : ∃ Y, Within Y P ∧ dim Y = share P ∧ 𝒜.sub R Y = 𝒜.ker R P := by
  obtain ⟨a, h, e⟩ := h
  obtain ⟨Y, w, d, s⟩ := exists_sub_kills 𝒜 R h
  have w := w.mono fun x m => (e x m).2
  exact ⟨Y, w, w.dim_le.antisymm (d ▸ share_mono fun x m => (e x m).1), by rw [s, ker_congr _ _ e, ker_kills _ _ h]⟩

theorem rk_ker (h : IsCond P) : rk (𝒜.ker R P) = rk (𝒜.top R) * share P := by
  obtain ⟨Y, -, d, e⟩ := exists_sub_ker 𝒜 R h; rw [← e, rk_sub, d]

theorem ker_eq_bot (h : ∀ x, Moderate x → P x → Null x) : 𝒜.ker R P = ⊥ := by
  classical
  grw [← le_bot_iff, ker_mono (Q := Kills fun i => (1 : Matrix (ι i) _ E)) _ _ (by simpa [Kills] using h), ker_kills _ _ .one]
  exact fun x m => op_one 𝒜 R m.1 ▸ Lin.Map.mem_preimage.1 m.2

theorem preimage_ker (b : Bounded a) (h : IsCond P) : 𝒜.top R ⊓ (𝒜.op R a).preimage (𝒜.ker R P) = 𝒜.ker R fun x => P fun i => a i *ᵥ x i := by
  obtain ⟨c, h, e⟩ := h
  rw [ker_congr _ _ e, ker_kills _ _ h, ker_congr (Q := Kills fun i => c i * a i) _ _ fun x m => by simp [e _ (b.moderate m), Kills], ker_kills _ _ (h.mul b)]
  ext x; simp [op_mem_top, op_op _ _ h b]

theorem exists_sub_eq (h : IsCond P) (Y) : ∃ Z ≤ Y, Within Z P ∧ 𝒜.sub R Z = 𝒜.sub R Y ⊓ 𝒜.ker R P := by
  obtain ⟨p, proj⟩ := exists_isProj Y
  obtain ⟨Z, w, -, e⟩ := exists_sub_ker 𝒜 R (h.comp (bounded_proj proj))
  have w : Within (Y ⊓ Z) P := fun x m k => by simpa only [fun i => (proj i).fix _ (k i).1] using w x m fun i => (k i).2
  refine ⟨_, inf_le_left, w, eq_of_le_of_rk_le (le_inf (sub_mono _ _ (by simp)) (sub_le_ker _ _ w)) ?_⟩
  have a := le_of_tendsto_of_tendsto' ((tendsto_sub 𝒜 R Y).add (tendsto_sub 𝒜 R Z)) ((tendsto_top 𝒜 R).add (tendsto_sub 𝒜 R (Y ⊓ Z))) fun i => by
    simp only [← mul_add, ← add_div, ← Nat.cast_add]; rw [← Submodule.finrank_sup_add_finrank_inf_eq]
    have := rk_nonneg (𝒜.top R); grw [finrank_le_card (Y i ⊔ Z i)]; rfl
  have b := (𝒜.op R p).rk_exact (𝒜.top R)
  have c := (𝒜.op R p).rk_exact (𝒜.top R ⊓ (𝒜.op R p).preimage (𝒜.ker R P))
  rw [inf_assoc, inf_eq_right.2 ((𝒜.op R p).preimage_mono (bot_le (a := 𝒜.ker R P))), Lin.Map.image_inf_preimage, preimage_ker _ _ (bounded_proj proj) h, ← e] at c
  rw [image_top, ← sub_eq _ _ proj] at b c; linarith

theorem exists_image (b : Bounded a) (h : IsCond P) {ε : ℝ} (pos : 0 < ε) : ∃ Z, rk (𝒜.sub R Z) ≤ rk ((𝒜.op R a).image (𝒜.ker R P)) + ε ∧
    ∀ x, Moderate x → P x → ∃ y, Null y ∧ ∀ i, a i *ᵥ x i - y i ∈ Z i := by
  classical
  obtain ⟨c, bc, e⟩ := h
  obtain ⟨Y, p, d, proj, bd, one, l⟩ := exists_outer (lt_add_of_pos_right (share (Kills c)) pos)
  obtain ⟨Z, le, w, s⟩ := exists_sub_eq 𝒜 R (isCond_kills b) Y
  obtain ⟨q, proj'⟩ := exists_isProj Z
  have inside : 𝒜.ker R (Kills c) ≤ 𝒜.sub R Y := ker_kills 𝒜 R bc ▸ fun x ⟨t, z⟩ => by
    rw [sub_eq _ _ proj]; refine Lin.Map.mem_image.2 ⟨x, trivial, ?_⟩
    simpa [← one, op_add _ _ (bounded_proj proj) (bd.mul bc), op_mul _ _ bd bc, Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 z)] using op_one 𝒜 R t
  let X i := (Y i ⊓ LinearMap.ker (q i).mulVecLin).map (a i).mulVecLin
  refine ⟨X, ?_, fun x m k => ?_⟩
  · have t := le_of_tendsto_of_tendsto' ((tendsto_sub 𝒜 R X).add (tendsto_sub 𝒜 R Z)) (tendsto_sub 𝒜 R Y) fun i => by
      rw [← mul_add, ← add_div, ← Nat.cast_add]; gcongr; simp
      have : Y i ⊓ LinearMap.ker (q i).mulVecLin ⊓ Z i = ⊥ := le_bot_iff.1 fun x m => ((proj' i).fix x m.2).symm.trans m.1.2
      grw [Submodule.finrank_map_le, ← Submodule.finrank_sup_add_finrank_inf_eq]; rw [this]
      simpa using Submodule.finrank_mono (sup_le inf_le_left (le i))
    have u := (𝒜.op R a).rk_exact (𝒜.sub R Y)
    rw [ker_kills _ _ b, ← inf_assoc, inf_eq_left.2 (sub_le_top ..)] at s
    have v := (𝒜.op R a).excess_image_le₄ (𝒜.sub R Y) (𝒜.ker R (Kills c))
    rw [excess_of_ge₂ inside, excess_of_ge₂ (Lin.Map.image_mono _ inside), rk_sub, rk_ker _ _ (isCond_kills bc)] at v
    rw [ker_congr _ _ e]; rw [← s] at u; nlinarith [rk_nonneg (𝒜.top R), rk_le_one (𝒜.top R)]
  refine ⟨_, (b.null (bd.null ((e x m).1 k))).add (w _ ((bounded_proj proj').moderate ((bounded_proj proj).moderate m)) fun i => (proj' i).mem _), fun i =>
    ⟨p i *ᵥ x i - q i *ᵥ p i *ᵥ x i, ⟨sub_mem ((proj i).mem _) (le i ((proj' i).mem _)), ?_⟩, ?_⟩⟩
  · simp [-mulVec_mulVec, mulVec_sub, (proj' i).fix _ ((proj' i).mem _)]
  · simp [eq_sub_of_add_eq' (one i), mul_sub, sub_mulVec, mulVec_sub]; abel

end Maass.Adic
