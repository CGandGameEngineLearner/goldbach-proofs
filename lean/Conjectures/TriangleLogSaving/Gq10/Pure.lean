import Conjectures.TriangleLogSaving.Gq10.Setup
import Conjectures.TriangleLogSaving.Gq10.Tags
import Conjectures.TriangleLogSaving.Gq10.BThinRows

-- Adapted from our GQ05 Ban.rare and GL06 BanExtra, using GR05 and kamyururi's Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open Crown EngineD

def pureRow (v : V) (i : Fin 7) (x : ℕ) : Prop :=
  ∀ j : Fin 10, groupOf j = i →
    let y := (x:ℤ) + extra v j
    ¬ (H v + 2*S v - y).toNat.Prime ∧
    ∀ d ∈ arms v, ¬ (H v + S v - (y+d)).toNat.Prime

private def badOffsets (v : V) : Finset ℤ :=
  (univ : Finset (Fin 10)).biUnion fun j =>
    (insert (-S v) (arms v)).image (fun d => extra v j - (H v + S v) + d)

private lemma badCount (v : V) : (badOffsets v).card ≤ 90 := by
  have b : (arms v).card ≤ 8 := by
    unfold arms
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (by simp))
  have c : (insert (-S v) (arms v)).card ≤ 9 :=
    (card_insert_le _ _).trans (by omega)
  unfold badOffsets
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum (fun _ _ => card_image_le.trans c)).trans (by simp)

private lemma offsetBounds {N : ℕ} {v : V} (h : RangeData N v) (i : Fin 7) :
    (∀ a ∈ gs v i, |a| ≤ 100*(N:ℤ) ∧ -H v ≤ a) ∧
    (∀ a ∈ badOffsets v, |a| ≤ 100*(N:ℤ) ∧ a < -H v) := by
  have ds := h.ds
  have hh := h.hh
  have ss := h.ss
  have ex (j : Fin 10) : 0 ≤ extra v j ∧ 3*extra v j ≤ S v := by
    fin_cases j <;> simp [extra] <;> omega
  constructor
  · intro a ha
    obtain ⟨⟨j,k⟩,_,rfl⟩ := mem_image.mp ha
    have := ex j
    have ht : -H v ≤ tag v k ∧ tag v k ≤ S v := by
      fin_cases k <;> simp [tag] <;> omega
    simp only [loc,abs_le]
    omega
  intro a ha
  obtain ⟨j,_,ha⟩ := mem_biUnion.mp ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  have b : -S v ≤ d ∧ 6*d ≤ S v := by
    rcases mem_insert.mp hd with rfl|hd
    · omega
    simp only [arms,mem_union,mem_image] at hd
    rcases hd with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ <;> fin_cases k <;>
      simp [D] at ds ⊢ <;> omega
  have := ex j
  rw [abs_le]
  omega

private lemma budgetPure {k N R T U : ℝ} {m : ℕ}
    (hk : 0 < k) (hn : 0 < N) (hr : 1 ≤ R) (hb : 180/k < R)
    (hs : k*N ≤ U*R^m) (ht : T*R^(m+2) ≤ N*R^(1/32:ℝ)) : 180*T ≤ U := by
  have hp : 0 < R := by linarith
  have hl := mul_lt_mul_of_pos_right ((div_lt_iff₀ hk).mp hb) hn
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
    (show (1:ℝ)/32 ≤ 1 by norm_num)) hn.le
  rw [rpow_one] at he
  have hh := mul_le_mul_of_nonneg_right hs hp.le
  rw [pow_succ,← mul_assoc] at ht
  have hle := le_of_mul_le_mul_right (ht.trans he) hp
  rw [pow_succ] at hle
  apply le_of_mul_le_mul_right _ (show 0 < R^m*R by positivity)
  linarith only [hle,hh,hl]

private lemma remain (v : V) (i : Fin 7) (U : Finset ℕ)
    (small : ∀ a ∈ badOffsets v,
      180*(U.filter fun x : ℕ => (-(x:ℤ)-a).toNat.Prime).card ≤ U.card) :
    ∃ R ⊆ U, U.card ≤ 2*R.card ∧ ∀ x ∈ R, pureRow v i x := by
  let A := badOffsets v
  let T := fun a : ℤ => U.filter fun x : ℕ => (-(x:ℤ)-a).toNat.Prime
  have loss : 180*(A.biUnion T).card ≤ 90*U.card := by
    calc
      _ ≤ 180*(∑ a ∈ A, (T a).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ a ∈ A, 180*(T a).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _a ∈ A, U.card := sum_le_sum small
      _ ≤ _ := by simpa [A] using Nat.mul_le_mul_right U.card (badCount v)
  refine ⟨U \ A.biUnion T,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff (t := U) (s := A.biUnion T)
    omega
  intro x hx j _
  obtain ⟨hxu,hxa⟩ := mem_sdiff.mp hx
  have avoid (d : ℤ) (hd : d ∈ insert (-S v) (arms v)) :
      ¬ (H v + S v - ((x:ℤ) + extra v j + d)).toNat.Prime := by
    intro hp
    apply hxa
    have had : extra v j - (H v + S v) + d ∈ A := by
      unfold A badOffsets
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨d,hd,rfl⟩⟩
    refine mem_biUnion.mpr ⟨_,had,?_⟩
    unfold T
    refine mem_filter.mpr ⟨hxu,?_⟩
    rw [show -(x:ℤ)-(extra v j - (H v + S v) + d) =
      H v + S v - ((x:ℤ) + extra v j + d) by ring]
    exact hp
  refine ⟨?_,fun d hd => avoid d (mem_insert_of_mem hd)⟩
  simpa only [show H v + S v - ((x:ℤ) + extra v j + -S v) =
    H v + 2*S v - ((x:ℤ) + extra v j) by ring] using avoid (-S v) (mem_insert_self _ _)

theorem pureMany (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∀ (v : V), RangeData N v → ∀ (i : Fin 7) (U : Finset ℕ),
   (∀ x ∈ U, okRow N v x i ∧ 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ)) →
   k * N ≤ (U.card:ℝ) * root N ^ charge i →
   ∃ R ⊆ U, U.card ≤ 2*R.card ∧ ∀ x ∈ R, pureRow v i x := by
  have tr : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [thinRows,RowAux.scales 1 one_pos,tr.eventually (eventually_gt_atTop (180/k))]
    with N hs hsc hb v h i U hu hsize
  obtain ⟨z,_,_,_,_,hr,_,_,_,_,hy,_,hz,_⟩ := hsc
  have hn := h.big
  have hh := h.hh
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hg,hf⟩ := tally h i
  have hcheap := (DenseQ.cheap i).1
  have sub : fs v i ⊆ gs v i :=
    image_mono (loc v) (fun k hk => mem_filter.mpr ⟨mem_univ k,(mem_filter.mp hk).2⟩)
  obtain ⟨bg,ba⟩ := offsetBounds h i
  let A := badOffsets v
  let T := fun a : ℤ => U.filter fun x : ℕ => (-(x:ℤ)-a).toNat.Prime
  have small (a : ℤ) (ha : a ∈ A) : 180*(T a).card ≤ U.card := by
    obtain ⟨absA,ltA⟩ := ba a ha
    have ng : a ∉ gs v i := fun ha' => ltA.not_ge (bg a ha').2
    have nf : a ∉ fs v i := fun ha' => ng (sub ha')
    have bd := hs (insert a (fs v i)) (insert a (gs v i)) (T a)
      (insert_subset_insert a sub) (by rw [card_insert_of_notMem ng]; omega) (by
        intro b hmem
        rcases mem_insert.mp hmem with rfl|hmem
        · exact absA
        exact (bg b hmem).1) (by
        intro x hx
        obtain ⟨hxu,hp⟩ := mem_filter.mp hx
        obtain ⟨⟨hgs,hfs⟩,_,hxu'⟩ := hu x hxu
        have pr : ((x:ℤ)+a).natAbs.Prime ∧ N ≤ ((x:ℤ)+a).natAbs := by
          rw [show ((x:ℤ)+a).natAbs = (-(x:ℤ)-a).toNat by omega]
          exact ⟨hp,by omega⟩
        refine ⟨by omega,?_,?_⟩
        · intro b hmem p hp'
          rcases mem_insert.mp hmem with rfl|hmem
          · intro hd
            have hd' : p ∣ ((x:ℤ)+b).natAbs := by
              simpa using Int.natAbs_dvd_natAbs.mpr hd
            have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hp') pr.1).mp hd'
            have := pr.2
            have := Nat.le_of_mem_primesLE hp'
            omega
          exact hgs b hmem p hp'
        intro b hmem
        rcases mem_insert.mp hmem with rfl|hmem
        · exact pr
        exact hfs b hmem)
    rw [card_insert_of_notMem ng,card_insert_of_notMem nf,
      show (gs v i).card+1+((fs v i).card+1) = charge i+2 by omega] at bd
    exact_mod_cast budgetPure hk hN hr hb hsize bd
  exact remain v i U small

end DenseQ
