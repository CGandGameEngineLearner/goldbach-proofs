import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Band

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN Function MulAction
open scoped Classical ComplexConjugate
noncomputable section
variable {A F Z : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}
  {K : Subgroup (Big m A)} {U : Bool → Submodule ℂ (Big m A → ℂ)}
  {h : Big m A → ℤ} {w : Big m A → ℂ} {tw : Family (Big m A)}
  {s : Scale h U} {S : Samples s Z}

abbrev fibre (φ : F →+* A) (K : Subgroup (Big m A)) (g : Big m A) :=
  Unfold.J (gamma φ m) K (mid A m) g

abbrev proper (φ : F →+* A) (K : Subgroup (Big m A)) :=
  ∀ x : Big m A ⧸ K, Finite (stabilizer (gamma φ m) x)

def mass (φ : F →+* A) (K : Subgroup (Big m A)) (w : Big m A → ℂ) (g : Big m A) :=
  (w g / mult φ K g) * (Nat.card (fibre φ K g) : ℂ) * conj (w g)

lemma mult_nat (hp : proper φ K) (B : input φ K h w U tw) (g : Big m A) :
    ∃ a : ℕ, 0 < a ∧ mult φ K g = a := by
  let : Finite (fibre φ K g) := B.fin g
  exact (middle_slice (gamma φ m) K g).positive (fun x => by
    have := hp x
    exact Unfold.finite_stab _ _)

lemma mass_pos (hp : proper φ K) (B : input φ K h w U tw) (g : Big m A) :
    ∃ a : ℝ, 0 < a ∧ (a : ℂ) = mass φ K w g := by
  obtain ⟨n,hn,he⟩ := mult_nat hp B g
  let : Finite (fibre φ K g) := B.fin g
  have hp' : 0 < (Nat.card (fibre φ K g) : ℝ) := by exact_mod_cast Nat.card_pos
  refine ⟨‖w g‖ ^ 2 / n * Nat.card (fibre φ K g),mul_pos
    (div_pos (pow_pos (norm_pos_iff.mpr (B.hw g)) 2) (by exact_mod_cast hn)) hp',?_⟩
  rw [mass,he,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_natCast,← Complex.mul_conj']
  ring

structure Representatives (D : Band φ K) (S : Samples s Z) (w : Big m A → ℂ) : Prop where
  inside : ∀ z, D.inside (S.pt z)
  unique : ∀ i j, related φ K (S.pt i) (S.pt j) → i = j
  cover : ∀ x : space h U, ∀ g, D.inside g → x.val g ≠ 0 → ∃ z, related φ K g (S.pt z)
  value : ∀ z, (S.wt z : ℂ) = mass φ K w (S.pt z)

namespace Representatives
variable {D : Band φ K} (R : Representatives D S w) [Nontrivial A]

lemma seed_eq (L : Level φ K h w U) (B : input φ K h w U tw) (x : space h U)
    {a b : Big m A} (e : related φ K a b) : seed w x a = seed w x b := by
  have P := L.properties B x
  obtain ⟨p,hp,u,hu,k,hk,h⟩ := (rel_iff ..).mp e
  rw [← P.left _ hp,h,P.right k hk,P.inv u hu]

include R in
set_option maxHeartbeats 800000 in
lemma expansion (L : Level φ K h w U) (B : input φ K h w U tw) (hp : proper φ K)
    (x : space h U) : Unfold.Expansion (par φ m) (fun z => fibre φ K (S.pt z))
      (fun z => pnt φ K (S.pt z)) (S.supportSet x)
      (fun z => w (S.pt z) / mult φ K (S.pt z) * x.val (S.pt z)) (D.cut (seed w x)) := by
  intro y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  change D.cut (seed w x) (Unfold.base K g) =
    ∑ z ∈ S.supportSet x, w (S.pt z) / mult φ K (S.pt z) * x.val (S.pt z) *
      Unfold.multiplicity (par φ m) (pnt φ K (S.pt z)) (Unfold.base K g)
  rw [D.cut_val (L.properties B x).right]
  have val (z : Z) : Unfold.multiplicity (par φ m) (pnt φ K (S.pt z)) (Unfold.base K g) =
      if related φ K g (S.pt z) then mult φ K (S.pt z) else 0 := by
    let : Finite (fibre φ K (S.pt z)) := B.fin _
    exact (middle_slice (gamma φ m) K (S.pt z)).value (fun a => by
      have := hp a
      exact Unfold.finite_stab _ _) _
  have term (z : Z) (hz : ¬ related φ K g (S.pt z)) :
      Unfold.multiplicity (par φ m) (pnt φ K (S.pt z)) (Unfold.base K g) = 0 := by
    rw [val,ite_eq_right hz]
  by_cases hc : ∃ z, related φ K g (S.pt z)
  · obtain ⟨z,hz⟩ := hc
    have hi := (D.equiv hz).mpr (R.inside z)
    rw [ite_eq_left hi,seed_eq L B x hz,Finset.sum_eq_single z]
    · obtain ⟨n,hn,he⟩ := mult_nat hp B (S.pt z)
      have hne : mult φ K (S.pt z) ≠ 0 := he ▸ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)
      rw [val,ite_eq_left hz,seed,mul_right_comm,div_mul_cancel₀ _ hne]
    · intro i _ hi
      rw [term i (fun hv => hi (R.unique i z (rel_trans (rel_symm hv) hz))),mul_zero]
    · intro hnot
      have hx : x.val (S.pt z) = 0 := by
        by_contra hn
        exact hnot ((S.finite x).mem_toFinset.mpr hn)
      rw [hx,mul_zero,zero_mul]
  · rw [Finset.sum_eq_zero (fun z _ => by rw [term z (fun hv => hc ⟨z,hv⟩),mul_zero])]
    split
    next hg =>
      have hx : x.val g = 0 := by
        by_contra hn
        exact hc (R.cover x g hg hn)
      rw [seed,hx,mul_zero]
    next => rfl

def measure (L : Level φ K h w U) (B : input φ K h w U tw) (hp : proper φ K) :
    Measure B S (par φ m) (Big m A ⧸ K) where
  finite := hp
  ne _ := inferInstance
  orbit z := pnt φ K (S.pt z)
  coeff z := w (S.pt z) / mult φ K (S.pt z)
  norm z := (R.value z).symm
  trim x := D.cut (seed w x)
  expand := R.expansion L B hp
  fixed := by
    intro x a y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    change Unfold.theta _ _ (Unfold.base K (a.val*g)) = Unfold.theta _ _ (Unfold.base K g)
    rw [D.theta L B,D.theta L B,D.left _ a.property,(L.automorphic B x).1 _ a.property]
  eval := by
    intro x z j
    change Unfold.theta _ _ (Unfold.base K (j.out.val*S.pt z)) = _
    rw [D.theta L B,ite_eq_left ((D.rad _ j.out.property _).mpr (R.inside z))]
  full := D.full L B

end Representatives
end
end Packet.Cuspidal