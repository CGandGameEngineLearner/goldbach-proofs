import Conjectures.TriangleLogSaving.Gp03

-- Adapted from kamyururi's verified TriangleLogSaving.Gp03 and Gu01.
open Finset
open scoped Classical
namespace SignedGF
lemma count (n k e y : ℕ) (S : Finset ℤ) (T : Finset (Finset ℤ)) (C : ℝ)
    (hk : e < k) (hk' : 2*(k:ℝ) ≤ Real.sqrt (Real.log n))
    (hy : 2 ≤ y) (_hy' : 2*y < n) (hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ n)
    (ht : T.card ≤ 2^(3*k)*k^k)
    (hg : ∀ x ∈ S, ∃ A ∈ T, A.card = k ∧ ∃ E : Finset ℤ, E.card ≤ e ∧
      ∀ a ∈ A, a ∉ E → ∃ b : ℕ, x+a = (b:ℤ) ∧ 2*b < n ∧ y < (n-b).minFac)
    (sieve : ∀ D : Finset ℤ, D.Nonempty → (D.card:ℝ) ≤ Real.sqrt (Real.log n) →
      (∀ a ∈ D, |a| ≤ 2*(n:ℤ)) → ∀ y : ℕ, 2 ≤ y → ∀ T : Finset ℕ,
      (∀ x ∈ T, x ≤ n ∧ ∀ a ∈ D, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ) + a) →
      (T.card:ℝ) ≤ 4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^D.card +
        (y:ℝ)^(16*D.card)) (hC : 0 < C) :
    (S.card:ℝ) ≤ (2:ℝ)^(3*k)*(k:ℝ)^k*2^k *
      (4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^(k-e) +
       (y:ℝ)^(16*(k-e))) := by
  let R := 4*n*(C*Real.log (Real.log n)/Real.log ((y:ℝ)+1))^(k-e) +
       (y:ℝ)^(16*(k-e))
  have hlog : 0 ≤ Real.log (Real.log n) := by
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    exact Real.log_nonneg (Real.one_le_sqrt.mp (by linarith only [hk1,hk']))
  have hly : 0 ≤ Real.log ((y:ℝ)+1) := Real.log_nonneg (by simp)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let U := T.filter fun A => A.card = k
  let W := fun A : Finset ℤ => A.powerset.filter fun D => D.card = k-e
  let L := U.biUnion W
  have hL : L.card ≤ 2^(3*k)*k^k*2^k := by
    calc
      _ ≤ ∑ A ∈ U, (W A).card := card_biUnion_le
      _ ≤ ∑ _A ∈ U, 2^k := by
        refine sum_le_sum fun A ha => ?_
        apply le_trans (card_filter_le _ _)
        rw [card_powerset,(mem_filter.mp ha).2]
      _ = U.card * 2^k := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ht)
  let hit := fun x a : ℤ => ∃ b : ℕ, x+a = (b:ℤ) ∧ 2*b < n ∧ y < (n-b).minFac
  let B := fun D : Finset ℤ => S.filter fun x => ∀ a ∈ D, hit x a
  have hcover : S ⊆ L.biUnion B := by
    intro x hx
    obtain ⟨A,hA,hkA,E,hE,hgood⟩ := hg x hx
    have hbig : k-e ≤ (A \ E).card := by
      have haux : A.card ≤ (A \ E).card + E.card := card_le_card_sdiff_add_card
      omega
    obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq hbig
    refine mem_biUnion.mpr ⟨D,?_,mem_filter.mpr ⟨hx,?_⟩⟩
    · exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨hA,hkA⟩,
        mem_filter.mpr ⟨mem_powerset.mpr (hD.trans sdiff_subset), hcard⟩⟩
    · intro a ha
      exact hgood a (mem_sdiff.mp (hD ha)).1 (mem_sdiff.mp (hD ha)).2
  have hleaf (D : Finset ℤ) (hd : D ∈ L) : ((B D).card:ℝ) ≤ R := by
    obtain ⟨_,_,hd'⟩ := mem_biUnion.mp hd
    have hcard : D.card = k-e := (mem_filter.mp hd').2
    by_cases hne : (B D).Nonempty
    · let F := D.image fun a : ℤ => a-(n:ℤ)
      have hF : F.card = k-e := by
        unfold F
        rw [card_image_of_injective _ (by
          intro a b he; exact sub_left_inj.mp he),hcard]
      have hFne : F.Nonempty := card_pos.mp (by omega)
      have hFsmall : (F.card:ℝ) ≤ Real.sqrt (Real.log n) := by
        apply le_trans _ hk'
        exact_mod_cast (show F.card ≤ 2*k by omega)
      have hFb : ∀ a ∈ F, |a| ≤ 2*(n:ℤ) := by
        obtain ⟨x,hx⟩ := hne
        obtain ⟨hxs,hgood⟩ := mem_filter.mp hx
        obtain ⟨hx0,hxn⟩ := hs x hxs
        intro a ha
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        obtain ⟨b,he,hb,_⟩ := hgood u hu
        exact abs_le.mpr ⟨by omega,by omega⟩
      let X := (B D).image Int.toNat
      have hnat (x : ℤ) (hx : x ∈ B D) : (x.toNat:ℤ) = x :=
        Int.toNat_of_nonneg (hs x (mem_filter.mp hx).1).1
      have hX : X.card = (B D).card := by
        apply card_image_of_injOn
        intro x hx z hz he
        exact (hnat x hx).symm.trans ((congrArg (fun a : ℕ => (a:ℤ)) he).trans (hnat z hz))
      have havoid : ∀ x ∈ X, x ≤ n ∧ ∀ a ∈ F, ∀ p ∈ y.primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a := by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨hzS,hgood⟩ := mem_filter.mp hz
        obtain ⟨hz0,hzn⟩ := hs z hzS
        refine ⟨by omega,?_⟩
        intro a ha p hp hdiv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        obtain ⟨b,he,hb,hprime⟩ := hgood u hu
        obtain ⟨hpy,hpp⟩ := Nat.mem_primesLE.mp hp
        have hpd : p ∣ n-b := by
          rw [← Int.natCast_dvd_natCast, Int.ofNat_sub (by omega : b ≤ n),
            show (n:ℤ)-b = -((z.toNat:ℤ)+(u-n)) by omega,Int.dvd_neg]
          exact hdiv
        have hle := (Nat.minFac_le_of_dvd hpp.two_le hpd).trans hpy
        exact (not_lt_of_ge hle) hprime
      have hfin := sieve F hFne hFsmall hFb y hy X havoid
      rwa [hX,hF] at hfin
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      exact hR
  have hc : (S.card:ℝ) ≤ ∑ D ∈ L, ((B D).card:ℝ) := by
    exact_mod_cast ((card_le_card hcover).trans card_biUnion_le)
  apply (hc.trans (sum_le_sum hleaf)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hR
end SignedGF
