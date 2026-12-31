-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.TwoLegs.Square.Kernels

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {α : Type*} {δ ε r : ℝ} {K S X : L.Sub Unit} {R : Set Site}

theorem exists_list (Y : α → L.Sub Unit) (p : 0 < δ) : ∃ T : Finset α, T.card * δ ≤ 1 ∧ ∀ a, exc (T.inf Y) (Y a) ≤ δ := by
  classical
  by_contra! h
  have key (n : ℕ) : ∃ T : Finset α, T.card ≤ n ∧ rk (T.inf Y) ≤ 1 - n * δ := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨T, c, l⟩ := ih
      obtain ⟨a, lt⟩ := h T (by nlinarith [rk_nonneg (T.inf Y), (Nat.cast_le (α := ℝ)).2 c])
      rw [excess_eq_rank_sub_rank_inf₂, inf_comm] at lt
      exact ⟨insert a T, (T.card_insert_le a).trans (by omega), by rw [Finset.inf_insert]; push_cast; linarith⟩
  obtain ⟨n, lt⟩ := exists_nat_gt (1 / δ)
  obtain ⟨T, -, l⟩ := key n
  linarith [(div_lt_iff₀ p).1 lt, rk_nonneg (T.inf Y)]

def Consistent (K : L.Sub Unit) (ε r : ℝ) (Y : α → L.Sub Unit) : Prop := ∀ T : Finset α, r - ε - T.card * (ε * (1 - rk K)) ≤ rk (T.inf Y)

variable {N : Cover Θ Z}

theorem HasSections.consistent (h : HasSections K ε X) (k : N.field K) (x : N.field X) (z : α → Z) :
    Consistent K ε (rk X) fun a => N.act (z a) X ⊔ N.act (z a) K := fun T => by
  obtain ⟨S, n, big, small⟩ := h
  have le a : exc S (N.act (z a) X ⊔ N.act (z a) K) ≤ ε * (1 - rk K) := by
    rw [← N.act.const (z a) n, ← PHom.map_sup _ x k, PartialRankEmbedding.exc_apply_apply _ (N.act.constants_le n) (Class.sup _ x k)]
    simpa using small
  have := (excess_finsetInf_subspace_le S T _).trans (T.sum_le_card_nsmul _ _ fun a _ => le a)
  rw [nsmul_eq_mul] at this
  linarith [rk_le_rk_add_excess S (T.inf fun a => N.act (z a) X ⊔ N.act (z a) K)]

theorem Consistent.exists_mem {Y : α → L.Sub Unit} (h : Consistent K (δ ^ 2) r Y) (m : ∀ a, N.field (Y a)) (k : rk K < 1) (p : 0 < δ) :
    ∃ S, N.field S ∧ r - δ ^ 2 - δ ≤ rk S ∧ ∀ a, exc S (Y a) ≤ δ * (1 - rk K) := by
  obtain ⟨T, c, e⟩ := exists_list Y (mul_pos p (sub_pos.2 k))
  exact ⟨_, Class.finsetInf _ fun a _ => m a, by nlinarith [h T], e⟩

instance instNeBotCarrierComapRealPosAtTop_gaussianModel : (comap Z.pos atTop).NeBot := NeBot.comap_of_surj inferInstance fun t => ⟨_, Z.pos_real t⟩

variable [HasCopies L]

theorem IsKernel.eventually_fills (k : IsKernel N ε K) (s : N.field S) (e : 0 < ε) :
    ∀ᶠ z in comap Z.pos atTop, (rk S - 2 * ε) * (1 - rk K) ≤ exc S (N.act z K) := by
  obtain ⟨a, t⟩ := exists_tendsto_excess N s k.mem
  have := k.fills (.id L) (S := S) (e := a) (l := comap Z.pos atTop) fun z => by
    simpa [Function.comp_def] using t.comp (f := (z * ·)) (tendsto_comap_iff.2 (by
      simpa [Function.comp_def] using tendsto_atTop_add_const_left (comap Z.pos atTop) (Z.pos z) tendsto_comap))
  simp only [Nat.card_unique, Nat.cast_one] at this
  exact t.eventually_const_le (by nlinarith [k.rk_lt])

theorem Consistent.interpolate {X : α → L.Sub Unit} {z : α → Z} (h : Consistent K (δ ^ 2) r fun a => X a ⊔ N.act (z a) K) (k : IsKernel N (δ ^ 2) K)
    (o : On Rᶜ K) (m : ∀ a, N.field (X a)) (p : 0 < δ) (one : δ ≤ 1) : ∃ S t, N.field S ∧
      ∀ a, t ≤ Z.pos (z a) → On R (X a) → rk (X a) ≤ r + δ → dist (S ⊔ N.act (z a) K) (X a ⊔ N.act (z a) K) ≤ 7 * δ * (1 - rk K) := by
  obtain ⟨S, s, big, small⟩ := h.exists_mem (fun a => Class.sup _ (m a) (N.act.mem _ k.mem)) k.rk_lt p
  obtain ⟨t, -, f⟩ := (atTop_basis.comap _).eventually_iff.1 (k.eventually_fills s (by positivity))
  refine ⟨S, t, s, fun a far on le => ?_⟩
  have e := exc_pow_eq_rk_mul_one_sub (On.indep_compl on (N.act.on (z a) k.mem o))
  have u := excess_sup_le₂ S (N.act (z a) K) (X a ⊔ N.act (z a) K)
  rw [excess_eq_zero₂.2 le_sup_right] at u
  have f := f far
  rw [PartialRankEmbedding.rk_eq _ k.mem, show (N.act (z a) K).pow Unit = N.act (z a) K by simp] at e
  rw [dist_eq_two_mul_excess]
  rw [exc] at e f
  linarith [small a, mul_le_mul_of_nonneg_right (show rk (X a) - (rk S - 2 * δ ^ 2) ≤ 5 * δ by nlinarith) (sub_pos.2 k.rk_lt).le]

end Maass.Legs.Square
