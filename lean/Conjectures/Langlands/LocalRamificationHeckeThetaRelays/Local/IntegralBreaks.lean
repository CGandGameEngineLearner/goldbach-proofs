import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Displacements

namespace LanglandsBCKit.LocalInterfaces

/-! A finite divisibility formulation of integral upper breaks.
At a strict drop after i, the upper coordinate is the sum of the
orders of groups 1 through i divided by the inertia order. -/

noncomputable section
namespace LanglandsBCLocal.Local.Lower

open Finset
variable {G J : Type*} [Group G] [Group J] [Finite G]
  {P : ℕ → Subgroup G} (r : G →* J) (anti : Antitone P)

def IntegralBreaks (P : ℕ → Subgroup G) : Prop :=
  ∀ i : ℕ, P (i+1) < P i → Nat.card (P 0) ∣ ∑ j ∈ range i, Nat.card (P (j+1))

include anti in
theorem atDrop [Fintype J] {i m : ℕ} {t : J} (lo : t ∈ (P i).map r)
    (hi : t ∉ (P (i+1)).map r) (h : i < m) :
    score P r m t = volume P (i+1) :=
  le_antisymm (scoreUpper r anti hi _) (scoreLower r anti lo h)

variable {q d : ℕ} (hq : 1 < q)
  (sizes : ∀ k < d, ∀ i : ℕ, q^k ≤ i → i < q^(k+1) →
    (q^(k+1) - q^k) * Nat.card (P i) = Nat.card (P 0))

include hq sizes

omit [Finite G] in
theorem block {k i : ℕ} (hk : k < d) (lo : q^k ≤ i) (hi : i < q^(k+1)) :
    Nat.card (P i) = Nat.card (P (q^k)) := by
  have lt : q^k < q^(k+1) := pow_lt_pow_right₀ hq k.lt_succ_self
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt)
    ((sizes k hk i lo hi).trans (sizes k hk _ le_rfl lt).symm)

omit [Finite G] in
theorem endpoint {k : ℕ} (hk : k ≤ d) :
    volume P (q^k) = (k+1) * Nat.card (P 0) := by
  induction k with
  | zero => simp [volumeFormula]
  | succ k ih =>
    have lt : q^k < q^(k+1) := pow_lt_pow_right₀ hq k.lt_succ_self
    have he : volume P (q^(k+1)) = volume P (q^k) +
        ∑ j ∈ range (q^(k+1)-q^k), Nat.card (P (q^k+j)) := by
      unfold volume
      exact (congrArg (fun n => ∑ j ∈ range n, Nat.card (P j))
        (Nat.add_sub_of_le lt.le).symm).trans (sum_range_add _ _ _)
    rw [he,ih (Nat.le_of_lt hk),sum_congr rfl (fun j hj => block hq sizes hk
      (Nat.le_add_right _ j) (by rw [mem_range] at hj; omega)),sum_const,card_range,
      smul_eq_mul,sizes _ hk _ le_rfl lt,Nat.succ_mul (k+1)]

include anti in
theorem endpointDrop (t : J) (ht : t ≠ 1) (h : t ∈ (P 0).map r) (stop : P (q^d) = ⊥) :
    ∃ k ≤ d, t ∈ (P (q^k-1)).map r ∧ t ∉ (P (q^k)).map r := by
  classical
  have hn : t ∉ (P (q^d)).map r := by rw [stop,Subgroup.map_bot,Subgroup.mem_bot]; exact ht
  have ex : ∃ k, t ∉ (P (q^k)).map r := ⟨d,hn⟩
  refine ⟨Nat.find ex,Nat.find_min' ex hn,?_,Nat.find_spec ex⟩
  cases e : Nat.find ex with
  | zero => simpa using h
  | succ k =>
    have hm : t ∈ (P (q^k)).map r := not_not.mp (Nat.find_min ex (by omega))
    have hk : k < d := by have := Nat.find_min' ex hn; omega
    have lt : q^k < q^(k+1) := pow_lt_pow_right₀ hq k.lt_succ_self
    have eq : P (q^(k+1)-1) = P (q^k) := Subgroup.eq_of_le_of_card_ge
      (anti (by omega)) (block hq sizes hk (by omega) (by omega)).ge
    rw [eq]
    exact hm

include anti in
theorem scoreMultiple [Fintype J] (stop : P (q^d) = ⊥) (t : J) (ht : t ≠ 1) :
    Nat.card (P 0) ∣ score P r (q^d) t := by
  by_cases h : t ∈ (P 0).map r
  · obtain ⟨k,hk,hl,hu⟩ := endpointDrop r anti hq sizes t ht h stop
    have hp := Nat.pow_pos (n := k) (Nat.zero_lt_of_lt hq)
    have hle := pow_le_pow_right₀ hq.le hk
    have sub := Nat.sub_add_cancel hp
    rw [atDrop (m := q^d) r anti hl (by rw [sub]; exact hu) (by omega),sub,endpoint hq sizes hk]
    exact dvd_mul_left _ _
  · have he := scoreUpper r anti h (q^d)
    rw [show volume P 0 = 0 from by simp [volumeFormula]] at he
    rw [Nat.eq_zero_of_le_zero he]
    exact dvd_zero _

include anti in
theorem integralQuotient [Finite J] (stop : P (q^d) = ⊥)
    {Q : ℕ → Subgroup J} (down : Antitone Q) {m : ℕ} (endQ : Q m = ⊥)
    (sum : ∀ t ≠ 1, Nat.card (Q 0) * length P r (q^d) t =
      Nat.card (P 0) * displacement Q m t) : IntegralBreaks Q := by
  let _ := Fintype.ofFinite J
  intro i hi
  obtain ⟨t,ht,hn⟩ := IsConcreteLE.exists_of_lt hi
  have ne : t ≠ 1 := fun e => hn (e.symm ▸ (Q _).one_mem)
  have lt : i < m := by
    by_contra! ge
    have hm := down ge ht
    rw [endQ,Subgroup.mem_bot] at hm
    exact ne hm
  have he := scaleScore P r sum t ne
  rw [atDrop (t := t) (MonoidHom.id J) down (by rw [Subgroup.map_id]; exact ht)
    (by rw [Subgroup.map_id]; exact hn) lt] at he
  obtain ⟨j,hj⟩ := scoreMultiple r anti hq sizes stop t ne
  rw [hj, ← mul_assoc,mul_comm (Nat.card (Q 0)),mul_assoc] at he
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P 0)) he
  rw [volumeFormula,sum_range_succ', add_comm] at eq
  exact (Nat.dvd_add_right (dvd_refl _)).mp ⟨j,eq.symm⟩

end LanglandsBCLocal.Local.Lower
end

end LanglandsBCKit.LocalInterfaces
