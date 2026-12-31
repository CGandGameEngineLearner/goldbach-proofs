-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Moduli.Regular.Tame

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Sheaf Filter Topology Set Rules MeasureTheory GaussianFoundations.Flow

variable {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

section
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {Φ : L.Sub (ι ⊕ Unit)} {Ψ : L.Sub (κ ⊕ Unit)} {X Y : L.Sub (ι × κ)}

def packTwo (Φ : L.Sub (ι ⊕ Unit)) (Ψ : L.Sub (κ ⊕ Unit)) (X : L.Sub (ι × κ)) : L.Sub Unit := pack Φ (pack (packAlong ι Ψ) X)

structure TwoPackings (S : Set Site) (Φ : L.Sub (ι ⊕ Unit)) (Ψ : L.Sub (κ ⊕ Unit)) : Prop where
  fst : IsPacking Φ
  snd : IsPacking Ψ
  on_fst : On Sᶜ Φ
  on_snd : On Sᶜ Ψ
  indep : Indep Φ Ψ

namespace TwoPackings
variable (h : TwoPackings S Φ Ψ)
include h

theorem symm : TwoPackings S Ψ Φ := ⟨h.2, h.1, h.4, h.3, h.5.symm⟩

theorem indep_half (o : On S X) : Indep (pack (packAlong ι Ψ) X) Φ :=
  Class.pack (GaussianFoundations.Apart Φ) (Class.packAlong _ h.indep.symm.apart) (On.indep_compl o h.on_fst)

theorem map_top : packTwo Φ Ψ ⊤ = ⊤ := by rw [packTwo, (h.snd.along ι).pack_top, h.fst.packs.pack_top]
theorem map_bot : packTwo Φ Ψ ⊥ = ⊥ := by rw [packTwo, (h.snd.along ι).pack_bot, h.fst.packs.pack_bot]

theorem map_inf (X Y) : packTwo Φ Ψ (X ⊓ Y) = packTwo Φ Ψ X ⊓ packTwo Φ Ψ Y := by
  simp only [packTwo, (h.snd.along ι).pack_inf, h.fst.packs.pack_inf]

theorem map_sup (o : On S X) (o' : On S Y) : packTwo Φ Ψ (X ⊔ Y) = packTwo Φ Ψ X ⊔ packTwo Φ Ψ Y := by
  rw [packTwo, (h.snd.along ι).pack_sup (On.indep_compl o h.on_snd).base (On.indep_compl o' h.on_snd).base,
    h.fst.packs.pack_sup (h.indep_half o).base (h.indep_half o').base]; rfl

theorem rk_eq (o : On S X) : Nat.card ι * Nat.card κ * rk (packTwo Φ Ψ X) = rk X := by
  have := h.fst.nonempty; have := h.snd.nonempty
  have := Nat.card_pos (α := ι); have := Nat.card_pos (α := κ)
  rw [packTwo, h.fst.rk_pack (h.indep_half o), h.snd.rk_packAlong (On.indep_compl o h.on_snd)]; field_simp

theorem card_mul_exc_packTwo (o : On S X) (o' : On S Y) : Nat.card ι * Nat.card κ * exc (packTwo Φ Ψ X) (packTwo Φ Ψ Y) = exc X Y := by
  rw [exc, ← h.map_sup o o', mul_sub, h.rk_eq o', h.rk_eq (Class.sup _ o o'), exc]

theorem le_iff (o : On S X) (o' : On S Y) : packTwo Φ Ψ X ≤ packTwo Φ Ψ Y ↔ X ≤ Y :=
  ⟨fun l => excess_eq_zero₂.1 (by rw [← h.card_mul_exc_packTwo o o', excess_eq_zero₂.2 l, mul_zero]), fun l => pack_mono (pack_mono l)⟩

theorem map_right {X : L.Sub κ} (o : On S X) : packTwo Φ Ψ (X.right ι) = pack Ψ X := by
  rw [packTwo, h.snd.pack_right, h.fst.packs.pack_pow (Indep.symm (Class.pack (GaussianFoundations.Apart Φ) h.indep.symm (On.indep_compl o h.on_fst))), pow_unit]

theorem comm (X : L.Sub (κ × ι)) : packTwo Φ Ψ (X.reindex (.prodComm κ ι)) = packTwo Ψ Φ X := by
  ext y
  have e : ((Φ.tens Ψ).map (Mat.snd.right _)).map (Mat.snd.left _) = ⊤ := by
    have := h.indep
    rw [← tens_map this, ← map_tens (by indep), h.fst.target, h.snd.target]; simp
  obtain ⟨_, ⟨a, m, rfl⟩, e⟩ := e.ge (mem_top (x := fun _ => y ()))
  obtain rfl : (fun _ => a (.inr (), .inr ())) = y := funext fun _ => by simpa using congrFun e ((), ())
  have split {α : Type} (f : α ⊕ Unit → L.M) : Sum.elim (fun i => f (.inl i)) (fun _ => f (.inr ())) = f := by ext (_ | _) <;> rfl
  have p k := (congrArg (· ∈ Φ) (split _)).mpr ((mem_tens.1 m).1 k)
  have q i := (congrArg (· ∈ Ψ) (split _)).mpr ((mem_tens.1 m).2 i)
  rw [packTwo, packTwo, h.fst.packs.mem_pack_iff (p (.inr ())), h.snd.packs.mem_pack_iff (q (.inr ())),
    (h.snd.along ι).mem_pack_iff (x := fun s => a (.inl s.1, .inl s.2)) (mem_packAlong.2 fun i => q (.inl i)),
    (h.fst.along κ).mem_pack_iff (x := fun s => a (.inl s.2, .inl s.1)) (mem_packAlong.2 fun k => p (.inl k))]
  simp

variable {C P : Class L} (x : PPoint C P Ω) (m : C Φ) (m' : C Ψ)
include m m'

theorem point : TwoPackings S (x Φ) (x Ψ) :=
  ⟨x.isPacking m h.1, x.isPacking m' h.2, x.on (x.le m) h.3, x.on (x.le m') h.4, x.indep (x.le m) (x.le m') h.5⟩

end TwoPackings
end

namespace SmoothCurve
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] (c : SmoothCurve L) {g : Equiv.Perm Site} {k k' : ℕ} {φ ψ : line → ℝ}

structure Unpacks (g : Equiv.Perm Site) (F G : Rules.Factor c.square) (Φ : L.Sub (Fin k ⊕ Unit)) (Ψ : L.Sub (Fin k' ⊕ Unit)) : Prop
    extends c.TwoLegs F G k k', TwoPackings (c.σ.sites ∪ g '' c.σ.sites) Φ Ψ where
  const_fst : c.C Φ
  const_snd : c.C Ψ
  width_fst : F.width = k
  width_snd : G.width = k'
  sites_fst : c.σ.sites ⊆ F.sites ∧ On F.sites Φ
  sites_snd : g '' c.σ.sites ⊆ G.sites ∧ On G.sites Ψ
  K_fst (φ : line → ℝ) : pack Φ (c.K k φ) = F.K φ
  K_snd (φ : line → ℝ) : pack Ψ (perm g (c.K k' φ)) = G.K φ
  T_fst (w) : pack Φ (c.σ.T k w) = F.T w
  T_snd (w) : pack Ψ (perm g (c.σ.T k' w)) = G.T w
  Γ_fst {ψ : line → ℝ} : c.square.Fin ψ → packTwo Φ Ψ (c.σ.Γ k (sheaf (perm g (c.K k' ψ)))) = F.Γ (G.K ψ)
  Γ_snd {ψ : line → ℝ} : c.square.Fin ψ → packTwo Ψ Φ ((c.σ.copy g).Γ k' (sheaf (c.K k ψ))) = G.Γ (F.K ψ)

theorem continuous_K_add_shift (F : Rules.Factor c.square) (p : IsProfile φ) (q : IsProfile ψ) : Continuous fun ξ => F.K (φ + line.shift ξ ψ) := by
  obtain ⟨k, l⟩ := exists_nat_ge (mass ψ + mass ψ)
  refine Metric.continuous_iff.2 fun z ε hε =>
    (Metric.continuous_iff.1 (c.continuous_tr (c.K k ψ)) z _ (mul_pos F.width_pos hε)).imp fun δ h => ⟨h.1, fun u d => ?_⟩
  refine lt_of_mul_lt_mul_left ((F.dist_K_le (p.add (q.shift u)) (p.add (q.shift z))).trans_lt (lt_of_eq_of_lt ?_ (h.2 u d))) F.width_pos.le
  rw [← c.K_shift q, ← c.K_shift q, Curve.K, Curve.K, Curve.Div.dist_K _ _ ((Curve.Div.mass_sup_le ..).trans
    (by simpa [c.mass_graph (q.shift _), mass] using l)), c.dist_graph (q.shift _) (q.shift _)]
  simp [dist₁]

end SmoothCurve
end GaussianFoundations.Moduli
