
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.Herbrand
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Restrict lower levels to H, and index their images by the H-clock. -/


noncomputable section
namespace LFInfra.HerbrandWD
namespace Lower

open Set

variable {G : Type*} [Group G] [Finite G] (F : Lower G) (H : Subgroup G)

def restrict : Lower H where
  level t := (F.level t).subgroupOf H
  anti _ _ h := Subgroup.subgroupOf_mono H (F.anti h)
  terminal := by
    obtain ⟨t, ht⟩ := F.terminal
    exact ⟨t, by rw [ht, Subgroup.bot_subgroupOf]⟩

variable [H.Normal]

def quotient : Lower (G ⧸ H) where
  level s := (F.level ((F.restrict H).psi s)).map (QuotientGroup.mk' H)
  anti _ _ h := Subgroup.map_mono (F.anti ((F.restrict H).strictMono_psi.monotone h))
  terminal := by
    obtain ⟨t, ht⟩ := F.terminal
    exact ⟨(F.restrict H).phi t, by rw [psi_phi, ht, Subgroup.map_bot]⟩

theorem quotient_at_phi (u : ℝ) :
    (F.quotient H).level ((F.restrict H).phi u) = (F.level u).map (QuotientGroup.mk' H) := by
  simp [quotient]

theorem order_factor {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (A : Subgroup G) :
    Nat.card (A.subgroupOf H) * Nat.card (A.map (QuotientGroup.mk' H)) = Nat.card A := by
  have h := Subgroup.card_ker_mul_card_range ((QuotientGroup.mk' H).comp A.subtype)
  have k : ((QuotientGroup.mk' H).comp A.subtype).ker =
      (QuotientGroup.mk' H).ker.comap A.subtype := rfl
  rw [k, QuotientGroup.ker_mk', MonoidHom.range_comp, A.range_subtype,
      ← Subgroup.card_map_of_injective A.subtype_injective, Subgroup.map_comap_eq,
      A.range_subtype] at h
  rw [Subgroup.subgroupOf, ← Subgroup.card_map_of_injective H.subtype_injective,
    Subgroup.map_comap_eq, H.range_subtype, inf_comm]
  exact h

theorem slope_factor (A : Subgroup G) : F.slope A =
    (F.restrict H).slope (A.subgroupOf H) *
    (F.quotient H).slope (A.map (QuotientGroup.mk' H)) := by
  have h0 := F.quotient_at_phi H 0
  rw [phi_zero] at h0
  unfold slope
  rw [h0, ← order_factor H A, ← order_factor H (F.level 0),
      Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
  rfl

/-- Two primitives with the same increments off a finite set have the same
increments everywhere. The induction splits at a cut strictly inside the interval. -/
theorem glue {s : Set ℝ} (hs : s.Finite) (f g : ℝ → ℝ)
    (h : ∀ a b, a ≤ b → Disjoint (Ioo a b) s → f b - f a = g b - g a)
    (a b : ℝ) (hab : a ≤ b) : f b - f a = g b - g a := by
  suffices lift : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x = g y - g x from
    lift a b le_rfl hab le_rfl
  clear hab
  revert h
  suffices main : (∀ x y, a ≤ x → x ≤ y → y ≤ b → Disjoint (Ioo x y) s →
      f y - f x = g y - g x) → ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x = g y - g x by
    exact fun h => main fun x y _ hxy _ => h x y hxy
  classical
  induction s, hs using Set.Finite.induction_on generalizing a b with
  | empty => exact fun h x y hax hxy hyb => h x y hax hxy hyb (by simp)
  | @insert c s _ _ ih =>
    intro h x y hax hxy hyb
    have aux : ∀ p q, a ≤ p → p ≤ q → q ≤ b → c ∉ Ioo p q → f q - f p = g q - g p := by
      intro p q hap hpq hqb hc
      apply ih (a := p) (b := q) _ p q le_rfl hpq le_rfl
      intro u v hpu huv hvq hd
      apply h u v (hap.trans hpu) huv (hvq.trans hqb)
      exact Set.disjoint_left.mpr fun z hz hzs => by
        rcases hzs with rfl | hz'
        · exact hc ⟨hpu.trans_lt hz.1, hz.2.trans_le hvq⟩
        · exact Set.disjoint_left.mp hd hz hz'
    by_cases hc : c ∈ Ioo x y
    · have hl := aux x c hax hc.1.le (hc.2.le.trans hyb) (by simp)
      have hr := aux c y (hax.trans hc.1.le) hc.2.le hyb (by simp)
      linarith
    · exact aux x y hax hxy hyb hc

private theorem tower_step {a b : ℝ} (hab : a ≤ b) (h : Disjoint (Ioo a b) F.breaks) :
    F.phi b - F.phi a = (F.quotient H).phi ((F.restrict H).phi b) -
      (F.quotient H).phi ((F.restrict H).phi a) := by
  obtain ⟨A, hA⟩ := F.step h
  have hr : ∀ t ∈ Ioo a b, (F.restrict H).level t = A.subgroupOf H :=
    fun t ht => congrArg (fun B : Subgroup G => B.subgroupOf H) (hA t ht)
  have hq : ∀ v ∈ Ioo ((F.restrict H).phi a) ((F.restrict H).phi b),
      (F.quotient H).level v = A.map (QuotientGroup.mk' H) := by
    intro v hv
    have hv' : (F.restrict H).psi v ∈ Ioo a b := by
      constructor
      · simpa using (F.restrict H).strictMono_psi hv.1
      · simpa using (F.restrict H).strictMono_psi hv.2
    exact congrArg (Subgroup.map (QuotientGroup.mk' H)) (hA _ hv')
  rw [F.affine_on hab hA, (F.quotient H).affine_on
      ((F.restrict H).strictMono_phi.monotone hab) hq,
    (F.restrict H).affine_on hab hr, F.slope_factor H A, mul_assoc]

theorem phi_tower (t : ℝ) :
    F.phi t = (F.quotient H).phi ((F.restrict H).phi t) := by
  have h := glue F.finite_breaks F.phi ((F.quotient H).phi ∘ (F.restrict H).phi)
    (fun _ _ => F.tower_step H)
  rcases le_total 0 t with ht | ht
  · simpa using h 0 t ht
  · simpa using h t 0 ht

theorem psi_tower (v : ℝ) :
    F.psi v = (F.restrict H).psi ((F.quotient H).psi v) := by
  apply F.strictMono_phi.injective
  rw [phi_psi, F.phi_tower H, phi_psi, phi_psi]

theorem upper_quotient (v : ℝ) :
    (F.quotient H).upper v = (F.upper v).map (QuotientGroup.mk' H) := by
  unfold upper
  rw [F.psi_tower H]
  rfl

end Lower
end LFInfra.HerbrandWD
