import Mathlib
import Conjectures.TriangleLogSaving.Gz01.Soundness2

namespace Gz01

def GzI : Finset ℕ := Finset.Ico 256 512

def GzCong (S T : Finset ℕ) : Prop :=
  ∃ a : ℤ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    (∀ x : ℤ, (∃ y ∈ S, x = a + s * (y : ℤ)) ↔ ∃ z ∈ T, x = (z : ℤ))

def GzTrans (X Y : Finset ℕ) (s : ℤ) : Prop :=
  ∀ z : ℤ, (∃ x ∈ X, z = (x : ℤ) + s) ↔ (∃ y ∈ Y, z = (y : ℤ))

lemma cong_symm {S T : Finset ℕ} (h : GzCong S T) : GzCong T S := by
  obtain ⟨a, s, rfl | rfl, hiff⟩ := h
  · refine ⟨-a, 1, Or.inl rfl, fun x => ?_⟩
    constructor
    · rintro ⟨z, hzT, rfl⟩
      obtain ⟨y, hyS, hy⟩ := (hiff (z : ℤ)).mpr ⟨z, hzT, rfl⟩
      exact ⟨y, hyS, by omega⟩
    · rintro ⟨y, hyS, rfl⟩
      obtain ⟨z, hzT, hz⟩ := (hiff (a + 1 * (y : ℤ))).mp ⟨y, hyS, rfl⟩
      exact ⟨z, hzT, by omega⟩
  · refine ⟨a, -1, Or.inr rfl, fun x => ?_⟩
    constructor
    · rintro ⟨z, hzT, rfl⟩
      obtain ⟨y, hyS, hy⟩ := (hiff (z : ℤ)).mpr ⟨z, hzT, rfl⟩
      exact ⟨y, hyS, by omega⟩
    · rintro ⟨y, hyS, rfl⟩
      obtain ⟨z, hzT, hz⟩ := (hiff (a + (-1) * (y : ℤ))).mp ⟨y, hyS, rfl⟩
      exact ⟨z, hzT, by omega⟩

lemma trans_symm {X Y : Finset ℕ} {s : ℤ} (h : GzTrans X Y s) : GzTrans Y X (-s) := by
  intro z
  have h1 := h (z + s)
  constructor
  · rintro ⟨y, hyY, rfl⟩
    obtain ⟨x, hxX, hx⟩ := h1.mpr ⟨y, hyY, by omega⟩
    exact ⟨x, hxX, by omega⟩
  · rintro ⟨x, hxX, rfl⟩
    obtain ⟨y, hyY, hy⟩ := h1.mp ⟨x, hxX, by omega⟩
    exact ⟨y, hyY, by omega⟩

lemma odd_coord_bij (x : ℕ) (h1 : 256 ≤ x) (h2 : x < 512) (hodd : Nat.mod x 2 = 1) :
    (x - 257) / 2 < 128 ∧ 257 + 2 * ((x - 257) / 2) = x := by
  have hm : x % 2 = 1 := hodd
  omega

theorem pair_to_valid128 {S T : Finset ℕ} {s : ℤ} {Wdom Tdom : Nat}
    (hWdom : Wdom < 2 ^ 128) (hTdom : Tdom < 2 ^ 128)
    (hSI : S ⊆ GzI) (hTI : T ⊆ GzI) (hcard : S.card = T.card)
    (hncong : ¬ GzCong S T) (hs : s ≠ 0) (htrans : GzTrans (S \ T) (T \ S) s)
    (hR : ∀ d ∈ Finset.Icc 1 255,
      (S.filter fun x => x + d ∈ S).card = (T.filter fun x => x + d ∈ T).card)
    (hSW : ∀ x ∈ S, Nat.mod x 2 = 1 ∧ Wdom.testBit ((x - 257) / 2) = true)
    (hTcond : Tdom = I128 ∨ ∀ x ∈ T, Nat.mod x 2 = 1 ∧ Tdom.testBit ((x - 257) / 2) = true) :
    ∃ (W A : Finset ℕ) (shNeg : Bool) (shAbs : Nat),
      (if shNeg then -(shAbs : ℤ) else (shAbs : ℤ)) * 2 = s ∧
      Valid128 W A shNeg shAbs Wdom Tdom ∧
      (W ∪ A).card = S.card ∧
      ((W ∪ A) \ maskSet B128).card = (S \ GzI.filter (fun x => (1024 - x).Prime)).card ∧
      ((W ∪ shiftSet A shNeg shAbs) \ maskSet B128).card =
        (T \ GzI.filter (fun x => (1024 - x).Prime)).card := by
  set Wn := S ∩ T
  set An := S \ T
  set Bn := T \ S
  set WZ : Finset ℤ := Wn.image (fun x : ℕ => (x : ℤ))
  set AZ : Finset ℤ := An.image (fun x : ℕ => (x : ℤ))
  set BZ : Finset ℤ := Bn.image (fun x : ℕ => (x : ℤ))
  set SZ : Finset ℤ := S.image (fun x : ℕ => (x : ℤ))
  set TZ : Finset ℤ := T.image (fun x : ℕ => (x : ℤ))
  have hinjZ : Function.Injective (fun x : ℕ => (x : ℤ)) := fun _ _ h => Int.ofNat_inj.mp h
  have hSZ_eq : AZ ∪ WZ = SZ := by
    rw [← Finset.image_union, Finset.sdiff_union_inter]
  have hTZ_eq : BZ ∪ WZ = TZ := by
    rw [← Finset.image_union]
    dsimp only [Bn, Wn]
    rw [Finset.inter_comm, Finset.sdiff_union_inter]
  have hdisjAW : Disjoint AZ WZ := by
    rw [Finset.disjoint_left]
    intro z hzA hzW
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨y, hyW, heq⟩ := Finset.mem_image.mp hzW
    have hxy : x = y := Int.ofNat_inj.mp heq.symm
    subst hxy
    exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_inter.mp hyW).2
  have hdisjBW : Disjoint BZ WZ := by
    rw [Finset.disjoint_left]
    intro z hzB hzW
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hzB
    obtain ⟨y, hyW, heq⟩ := Finset.mem_image.mp hzW
    have hxy : x = y := Int.ofNat_inj.mp heq.symm
    subst hxy
    exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hyW).1
  have hht : ∀ x : ℤ, x ∈ AZ ↔ x + s ∈ BZ := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hba⟩ := (htrans ((a : ℤ) + s)).mp ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨b, hb, hba.symm⟩
    · intro hxs
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hxs
      obtain ⟨a, ha, hab⟩ := (htrans (b : ℤ)).mpr ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨a, ha, by omega⟩
  have hRZ : ∀ d : ℤ, 0 < d →
      ((AZ ∪ WZ).filter fun x => x + d ∈ AZ ∪ WZ).card =
      ((BZ ∪ WZ).filter fun x => x + d ∈ BZ ∪ WZ).card := by
    intro d hd
    rw [hSZ_eq, hTZ_eq]
    by_cases hd255 : d ≤ 255
    · set dn := d.toNat
      have hdn_eq : (dn : ℤ) = d := Int.toNat_of_nonneg (by omega)
      have hdn_icc : dn ∈ Finset.Icc 1 255 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hS_bij : (SZ.filter fun x => x + d ∈ SZ).card = (S.filter fun x => x + dn ∈ S).card := by
        refine Finset.card_bij' (fun z _ => z.toNat) (fun x _ => (x : ℤ)) ?_ ?_ ?_ ?_
        · intro z hz
          obtain ⟨hzS, hzd⟩ := Finset.mem_filter.mp hz
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hzS
          obtain ⟨y, hyS, hy⟩ := Finset.mem_image.mp hzd
          refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
          rwa [show (x : ℤ).toNat + dn = y by omega]
        · intro x hx
          obtain ⟨hxS, hxd⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxS, rfl⟩,
            Finset.mem_image.mpr ⟨x + dn, hxd, by omega⟩⟩
        · intro z hz
          obtain ⟨hzS, _⟩ := Finset.mem_filter.mp hz
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzS
          omega
        · intro x _; omega
      have hT_bij : (TZ.filter fun x => x + d ∈ TZ).card = (T.filter fun x => x + dn ∈ T).card := by
        refine Finset.card_bij' (fun z _ => z.toNat) (fun x _ => (x : ℤ)) ?_ ?_ ?_ ?_
        · intro z hz
          obtain ⟨hzT, hzd⟩ := Finset.mem_filter.mp hz
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hzT
          obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp hzd
          refine Finset.mem_filter.mpr ⟨hxT, ?_⟩
          rwa [show (x : ℤ).toNat + dn = y by omega]
        · intro x hx
          obtain ⟨hxT, hxd⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxT, rfl⟩,
            Finset.mem_image.mpr ⟨x + dn, hxd, by omega⟩⟩
        · intro z hz
          obtain ⟨hzT, _⟩ := Finset.mem_filter.mp hz
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzT
          omega
        · intro x _; omega
      rw [hS_bij, hT_bij]
      exact hR dn hdn_icc
    · have hS0 : (SZ.filter fun x => x + d ∈ SZ).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨y, hyS, hy⟩ := Finset.mem_image.mp hz2
        have hxI := Finset.mem_Ico.mp (hSI hxS)
        have hyI := Finset.mem_Ico.mp (hSI hyS)
        omega
      have hT0 : (TZ.filter fun x => x + d ∈ TZ).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp hz2
        have hxI := Finset.mem_Ico.mp (hTI hxT)
        have hyI := Finset.mem_Ico.mp (hTI hyT)
        omega
      rw [hS0, hT0]
  have hmixZ := mixedZ AZ BZ WZ s hs hdisjAW hdisjBW hht hRZ
  have hAne : An.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hne
    have hST : S = T := Finset.eq_of_subset_of_card_le hsub hcard.ge
    apply hncong
    refine ⟨0, 1, Or.inl rfl, fun x => ?_⟩
    rw [hST]; simp
  have hWne : Wn.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hne
    have hAn : An = S := Finset.sdiff_eq_self_of_disjoint hdisj
    have hBn : Bn = T := Finset.sdiff_eq_self_of_disjoint hdisj.symm
    apply hncong
    refine ⟨s, 1, Or.inl rfl, fun x => ?_⟩
    have htr := htrans x
    rw [hAn, hBn] at htr
    simpa [add_comm] using htr
  have hAZne : AZ.Nonempty := hAne.image _
  have hWZne : WZ.Nonempty := hWne.image _
  have hs_even : 2 ∣ s := by
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨w0, hw0⟩ := hWne
    have ha0S : a0 ∈ S := (Finset.mem_sdiff.mp ha0).1
    have hw0S : w0 ∈ S := (Finset.mem_inter.mp hw0).1
    have hpos : 0 < (AZ.filter fun a => a + ((w0 : ℤ) - (a0 : ℤ)) ∈ WZ).card :=
      Finset.card_pos.mpr ⟨(a0 : ℤ), Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨a0, ha0, rfl⟩, by
          rw [show (a0 : ℤ) + ((w0 : ℤ) - (a0 : ℤ)) = (w0 : ℤ) by omega]
          exact Finset.mem_image.mpr ⟨w0, hw0, rfl⟩⟩⟩
    rw [hmixZ] at hpos
    obtain ⟨az, haz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hazA, hazW⟩ := Finset.mem_filter.mp haz
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hazA
    obtain ⟨w1, hw1, hw1eq⟩ := Finset.mem_image.mp hazW
    have ha1S : a1 ∈ S := (Finset.mem_sdiff.mp ha1).1
    have hw1S : w1 ∈ S := (Finset.mem_inter.mp hw1).1
    have hm1 : a0 % 2 = 1 := (hSW a0 ha0S).1
    have hm2 : w0 % 2 = 1 := (hSW w0 hw0S).1
    have hm3 : a1 % 2 = 1 := (hSW a1 ha1S).1
    have hm4 : w1 % 2 = 1 := (hSW w1 hw1S).1
    exact ⟨((w1 : ℤ) - (a1 : ℤ) + ((w0 : ℤ) - (a0 : ℤ))) / 2, by omega⟩
  obtain ⟨sh, hsh_eq⟩ := hs_even
  have hsh_ne : sh ≠ 0 := by omega
  have hnsAZ : ∀ c : ℤ, ∃ a ∈ AZ, c - a ∉ AZ := by
    intro c
    by_contra h
    push Not at h
    have hsymW := symmetricZ AZ WZ s c hAZne h hmixZ
    apply hncong
    refine ⟨c + s, -1, Or.inr rfl, fun x => ?_⟩
    constructor
    · rintro ⟨y, hyS, rfl⟩
      have hySZ : (y : ℤ) ∈ AZ ∪ WZ := by rw [hSZ_eq]; exact Finset.mem_image.mpr ⟨y, hyS, rfl⟩
      rcases Finset.mem_union.mp hySZ with hyA | hyW
      · have hca : c - (y : ℤ) ∈ AZ := h (y : ℤ) hyA
        have hcb : c - (y : ℤ) + s ∈ BZ := (hht _).mp hca
        obtain ⟨z, hzB, hz⟩ := Finset.mem_image.mp hcb
        exact ⟨z, (Finset.mem_sdiff.mp hzB).1, by omega⟩
      · have hcw : c + s - (y : ℤ) ∈ WZ := (hsymW (y : ℤ)).mp hyW
        obtain ⟨z, hzW, hz⟩ := Finset.mem_image.mp hcw
        exact ⟨z, (Finset.mem_inter.mp hzW).2, by omega⟩
    · rintro ⟨z, hzT, rfl⟩
      have hzTZ : (z : ℤ) ∈ BZ ∪ WZ := by rw [hTZ_eq]; exact Finset.mem_image.mpr ⟨z, hzT, rfl⟩
      rcases Finset.mem_union.mp hzTZ with hzB | hzW
      · have hzs : (z : ℤ) - s ∈ AZ := (hht ((z : ℤ) - s)).mpr (by rwa [show (z : ℤ) - s + s = (z : ℤ) by omega])
        have hca : c - ((z : ℤ) - s) ∈ AZ := h _ hzs
        obtain ⟨y, hyA, hy⟩ := Finset.mem_image.mp hca
        exact ⟨y, (Finset.mem_sdiff.mp hyA).1, by omega⟩
      · have hcw : c + s - (z : ℤ) ∈ WZ := (hsymW (z : ℤ)).mp hzW
        obtain ⟨y, hyW, hy⟩ := Finset.mem_image.mp hcw
        exact ⟨y, (Finset.mem_inter.mp hyW).1, by omega⟩
  have hnsWZ : ∀ c : ℤ, ∃ w ∈ WZ, c - w ∉ WZ := by
    intro c
    by_contra h
    push Not at h
    have hsymA := symmetricZ WZ AZ (-s) c hWZne h (mixedZ_swap AZ WZ s hmixZ)
    apply hncong
    refine ⟨c, -1, Or.inr rfl, fun x => ?_⟩
    constructor
    · rintro ⟨y, hyS, rfl⟩
      have hySZ : (y : ℤ) ∈ AZ ∪ WZ := by rw [hSZ_eq]; exact Finset.mem_image.mpr ⟨y, hyS, rfl⟩
      rcases Finset.mem_union.mp hySZ with hyA | hyW
      · have hca : c + (-s) - (y : ℤ) ∈ AZ := (hsymA (y : ℤ)).mp hyA
        have hcb : c + (-s) - (y : ℤ) + s ∈ BZ := (hht _).mp hca
        obtain ⟨z, hzB, hz⟩ := Finset.mem_image.mp hcb
        exact ⟨z, (Finset.mem_sdiff.mp hzB).1, by omega⟩
      · have hcw : c - (y : ℤ) ∈ WZ := h (y : ℤ) hyW
        obtain ⟨z, hzW, hz⟩ := Finset.mem_image.mp hcw
        exact ⟨z, (Finset.mem_inter.mp hzW).2, by omega⟩
    · rintro ⟨z, hzT, rfl⟩
      have hzTZ : (z : ℤ) ∈ BZ ∪ WZ := by rw [hTZ_eq]; exact Finset.mem_image.mpr ⟨z, hzT, rfl⟩
      rcases Finset.mem_union.mp hzTZ with hzB | hzW
      · have hzs : (z : ℤ) - s ∈ AZ := (hht ((z : ℤ) - s)).mpr (by rwa [show (z : ℤ) - s + s = (z : ℤ) by omega])
        have hca : c + (-s) - ((z : ℤ) - s) ∈ AZ := (hsymA _).mp hzs
        obtain ⟨y, hyA, hy⟩ := Finset.mem_image.mp hca
        exact ⟨y, (Finset.mem_sdiff.mp hyA).1, by omega⟩
      · have hcw : c - (z : ℤ) ∈ WZ := h (z : ℤ) hzW
        obtain ⟨y, hyW, hy⟩ := Finset.mem_image.mp hcw
        exact ⟨y, (Finset.mem_inter.mp hyW).1, by omega⟩
  have hAZ3 : 3 ≤ AZ.card := card_ge_three_of_not_sym AZ hAZne hnsAZ
  have hWZ3 : 3 ≤ WZ.card := card_ge_three_of_not_sym WZ hWZne hnsWZ
  have hendZ := endpoints_eqZ AZ WZ s hAZne hWZne hmixZ
  set shNeg : Bool := decide (sh < 0)
  set shAbs : Nat := sh.natAbs
  have hshZ : shiftZ shNeg shAbs = sh := by
    unfold shiftZ
    by_cases hneg : sh < 0
    · simp only [shNeg, hneg, decide_true, ↓reduceIte, shAbs]; omega
    · simp only [shNeg, hneg, decide_false, Bool.false_eq_true, ↓reduceIte, shAbs]; omega
  set W : Finset ℕ := Wn.image (fun x => (x - 257) / 2)
  set A : Finset ℕ := An.image (fun x => (x - 257) / 2)
  have hS_odd : ∀ x ∈ S, 256 ≤ x ∧ x < 512 ∧ Nat.mod x 2 = 1 := fun x hx =>
    ⟨(Finset.mem_Ico.mp (hSI hx)).1, (Finset.mem_Ico.mp (hSI hx)).2, (hSW x hx).1⟩
  have hT_odd : ∀ x ∈ T, 256 ≤ x ∧ x < 512 ∧ Nat.mod x 2 = 1 := by
    intro x hxT
    refine ⟨(Finset.mem_Ico.mp (hTI hxT)).1, (Finset.mem_Ico.mp (hTI hxT)).2, ?_⟩
    by_cases hxS : x ∈ S
    · exact (hSW x hxS).1
    · have hxB : x ∈ Bn := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
      obtain ⟨a, haA, haeq⟩ := (htrans (x : ℤ)).mpr ⟨x, hxB, rfl⟩
      have haodd : a % 2 = 1 := (hSW a (Finset.mem_sdiff.mp haA).1).1
      change x % 2 = 1
      omega
  have hcoord_inj : ∀ {X : Finset ℕ}, (∀ x ∈ X, 256 ≤ x ∧ x < 512 ∧ Nat.mod x 2 = 1) →
      Set.InjOn (fun x => (x - 257) / 2) (X : Set ℕ) := by
    intro X hX x1 hx1 x2 hx2 heq
    have h1 := odd_coord_bij x1 (hX x1 hx1).1 (hX x1 hx1).2.1 (hX x1 hx1).2.2
    have h2 := odd_coord_bij x2 (hX x2 hx2).1 (hX x2 hx2).2.1 (hX x2 hx2).2.2
    dsimp only at heq
    omega
  have hmemW : ∀ k, k ∈ W ↔ 257 + 2 * k ∈ Wn := by
    intro k
    constructor
    · intro hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hxS := (Finset.mem_inter.mp hx).1
      have hb := odd_coord_bij x (hS_odd x hxS).1 (hS_odd x hxS).2.1 (hS_odd x hxS).2.2
      rwa [hb.2]
    · intro hx
      have hxS := (Finset.mem_inter.mp hx).1
      have hb := odd_coord_bij (257 + 2 * k) (hS_odd _ hxS).1 (hS_odd _ hxS).2.1 (hS_odd _ hxS).2.2
      exact Finset.mem_image.mpr ⟨257 + 2 * k, hx, by omega⟩
  have hmemA : ∀ k, k ∈ A ↔ 257 + 2 * k ∈ An := by
    intro k
    constructor
    · intro hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hb := odd_coord_bij x (hS_odd x hxS).1 (hS_odd x hxS).2.1 (hS_odd x hxS).2.2
      rwa [hb.2]
    · intro hx
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hb := odd_coord_bij (257 + 2 * k) (hS_odd _ hxS).1 (hS_odd _ hxS).2.1 (hS_odd _ hxS).2.2
      exact Finset.mem_image.mpr ⟨257 + 2 * k, hx, by omega⟩
  have hAsh_prop : ∀ a ∈ A, (if shNeg then shAbs ≤ a else a + shAbs < 128) ∧
      257 + 2 * shiftNat shNeg shAbs a ∈ Bn ∧ Tdom.testBit (shiftNat shNeg shAbs a) = true := by
    intro a haA
    have haAn : 257 + 2 * a ∈ An := (hmemA a).mp haA
    have haS := (Finset.mem_sdiff.mp haAn).1
    have halt : a < 128 := by
      have := (hS_odd _ haS).2.1; omega
    obtain ⟨b, hbBn, hbeq⟩ := (htrans (((257 + 2 * a : ℕ) : ℤ) + s)).mp ⟨257 + 2 * a, haAn, rfl⟩
    have hbT := (Finset.mem_sdiff.mp hbBn).1
    have hbI := Finset.mem_Ico.mp (hTI hbT)
    have hcond : if shNeg then shAbs ≤ a else a + shAbs < 128 := by
      unfold shiftZ at hshZ
      by_cases hneg : sh < 0
      · have hsn : shNeg = true := decide_eq_true hneg
        simp only [hsn, ↓reduceIte] at hshZ ⊢
        omega
      · have hsn : shNeg = false := decide_eq_false hneg
        simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hshZ ⊢
        omega
    have hbeq_n : 257 + 2 * shiftNat shNeg shAbs a = b := by
      have hi := shiftNat_int hcond
      omega
    have hbtb : Tdom.testBit (shiftNat shNeg shAbs a) = true := by
      rcases hTcond with rfl | hTsub
      · rw [testBit_I128, decide_eq_true_eq]
        exact shiftNat_lt halt hcond
      · have h2 := (hTsub b hbT).2
        rwa [← hbeq_n, show (257 + 2 * shiftNat shNeg shAbs a - 257) / 2 = shiftNat shNeg shAbs a by omega] at h2
    exact ⟨hcond, hbeq_n ▸ hbBn, hbtb⟩
  have hmemShA : ∀ k, k ∈ shiftSet A shNeg shAbs ↔ 257 + 2 * k ∈ Bn := by
    intro k
    constructor
    · intro hk
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hk
      exact (hAsh_prop a haA).2.1
    · intro hkBn
      have hkT := (Finset.mem_sdiff.mp hkBn).1
      obtain ⟨a_x, haAn, haeq⟩ := (htrans ((257 + 2 * k : ℕ) : ℤ)).mpr ⟨257 + 2 * k, hkBn, rfl⟩
      have haS := (Finset.mem_sdiff.mp haAn).1
      have ha_bij := odd_coord_bij a_x (hS_odd a_x haS).1 (hS_odd a_x haS).2.1 (hS_odd a_x haS).2.2
      set a := (a_x - 257) / 2
      have haA : a ∈ A := Finset.mem_image.mpr ⟨a_x, haAn, rfl⟩
      have hint := shiftNat_int (hAsh_prop a haA).1
      exact Finset.mem_image.mpr ⟨a, haA, by omega⟩
  have hWcard : W.card = WZ.card := by
    rw [Finset.card_image_of_injOn (hcoord_inj (fun x hx => hS_odd x (Finset.mem_inter.mp hx).1)),
        Finset.card_image_of_injective _ hinjZ]
  have hAcard : A.card = AZ.card := by
    rw [Finset.card_image_of_injOn (hcoord_inj (fun x hx => hS_odd x (Finset.mem_sdiff.mp hx).1)),
        Finset.card_image_of_injective _ hinjZ]
  have hWne' : W.Nonempty := hWne.image _
  have hAne' : A.Nonempty := hAne.image _
  have hWmin_eq : 257 + 2 * (W.min' hWne' : ℤ) = WZ.min' hWZne := by
    apply le_antisymm
    · obtain ⟨x, hxW, hx⟩ := Finset.mem_image.mp (WZ.min'_mem hWZne)
      have hkx : (x - 257) / 2 ∈ W := Finset.mem_image.mpr ⟨x, hxW, rfl⟩
      have hle := W.min'_le _ hkx
      have hb := odd_coord_bij x (hS_odd x (Finset.mem_inter.mp hxW).1).1 (hS_odd x (Finset.mem_inter.mp hxW).1).2.1 (hS_odd x (Finset.mem_inter.mp hxW).1).2.2
      omega
    · have hm : 257 + 2 * W.min' hWne' ∈ Wn := (hmemW _).mp (W.min'_mem hWne')
      have hle := WZ.min'_le _ (Finset.mem_image.mpr ⟨257 + 2 * W.min' hWne', hm, rfl⟩)
      omega
  have hWmax_eq : 257 + 2 * (W.max' hWne' : ℤ) = WZ.max' hWZne := by
    apply le_antisymm
    · have hm : 257 + 2 * W.max' hWne' ∈ Wn := (hmemW _).mp (W.max'_mem hWne')
      have hle := WZ.le_max' _ (Finset.mem_image.mpr ⟨257 + 2 * W.max' hWne', hm, rfl⟩)
      omega
    · obtain ⟨x, hxW, hx⟩ := Finset.mem_image.mp (WZ.max'_mem hWZne)
      have hkx : (x - 257) / 2 ∈ W := Finset.mem_image.mpr ⟨x, hxW, rfl⟩
      have hle := W.le_max' _ hkx
      have hb := odd_coord_bij x (hS_odd x (Finset.mem_inter.mp hxW).1).1 (hS_odd x (Finset.mem_inter.mp hxW).1).2.1 (hS_odd x (Finset.mem_inter.mp hxW).1).2.2
      omega
  have hAmin_eq : 257 + 2 * (A.min' hAne' : ℤ) = AZ.min' hAZne := by
    apply le_antisymm
    · obtain ⟨x, hxA, hx⟩ := Finset.mem_image.mp (AZ.min'_mem hAZne)
      have hkx : (x - 257) / 2 ∈ A := Finset.mem_image.mpr ⟨x, hxA, rfl⟩
      have hle := A.min'_le _ hkx
      have hb := odd_coord_bij x (hS_odd x (Finset.mem_sdiff.mp hxA).1).1 (hS_odd x (Finset.mem_sdiff.mp hxA).1).2.1 (hS_odd x (Finset.mem_sdiff.mp hxA).1).2.2
      omega
    · have hm : 257 + 2 * A.min' hAne' ∈ An := (hmemA _).mp (A.min'_mem hAne')
      have hle := AZ.min'_le _ (Finset.mem_image.mpr ⟨257 + 2 * A.min' hAne', hm, rfl⟩)
      omega
  have hAmax_eq : 257 + 2 * (A.max' hAne' : ℤ) = AZ.max' hAZne := by
    apply le_antisymm
    · have hm : 257 + 2 * A.max' hAne' ∈ An := (hmemA _).mp (A.max'_mem hAne')
      have hle := AZ.le_max' _ (Finset.mem_image.mpr ⟨257 + 2 * A.max' hAne', hm, rfl⟩)
      omega
    · obtain ⟨x, hxA, hx⟩ := Finset.mem_image.mp (AZ.max'_mem hAZne)
      have hkx : (x - 257) / 2 ∈ A := Finset.mem_image.mpr ⟨x, hxA, rfl⟩
      have hle := A.le_max' _ hkx
      have hb := odd_coord_bij x (hS_odd x (Finset.mem_sdiff.mp hxA).1).1 (hS_odd x (Finset.mem_sdiff.mp hxA).1).2.1 (hS_odd x (Finset.mem_sdiff.mp hxA).1).2.2
      omega
  have hv : Valid128 W A shNeg shAbs Wdom Tdom := by
    refine ⟨hWdom, hTdom, by omega, ?_, ?_, fun a ha => ⟨(hAsh_prop a ha).1, (hAsh_prop a ha).2.2⟩,
      ?_, ?_, ?_, hWne', hAne', by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
    · intro k hk
      have hx := (hmemW k).mp hk
      have hxS := (Finset.mem_inter.mp hx).1
      have hlt : k < 128 := by have := (hS_odd _ hxS).2.1; omega
      have htb := (hSW _ hxS).2
      rw [show (257 + 2 * k - 257) / 2 = k by omega] at htb
      exact (mem_maskSet Wdom k).mpr ⟨hlt, htb⟩
    · intro k hk
      have hx := (hmemA k).mp hk
      have hxS := (Finset.mem_sdiff.mp hx).1
      have hlt : k < 128 := by have := (hS_odd _ hxS).2.1; omega
      have htb := (hSW _ hxS).2
      rw [show (257 + 2 * k - 257) / 2 = k by omega] at htb
      exact (mem_maskSet Wdom k).mpr ⟨hlt, htb⟩
    · rw [Finset.disjoint_left]
      intro k hkW hkA
      exact (Finset.mem_sdiff.mp ((hmemA k).mp hkA)).2 (Finset.mem_inter.mp ((hmemW k).mp hkW)).2
    · rw [Finset.disjoint_left]
      intro k hkW hkT
      exact (Finset.mem_sdiff.mp ((hmemShA k).mp hkT)).2 (Finset.mem_inter.mp ((hmemW k).mp hkW)).1
    · rw [Finset.disjoint_left]
      intro k hkA hkT
      exact (Finset.mem_sdiff.mp ((hmemShA k).mp hkT)).2 (Finset.mem_sdiff.mp ((hmemA k).mp hkA)).1
    · intro c
      obtain ⟨wz, hwz, hnot⟩ := hnsWZ (514 + 2 * c)
      obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.mp hwz
      have hxS := (Finset.mem_inter.mp hxW).1
      have hb := odd_coord_bij x (hS_odd x hxS).1 (hS_odd x hxS).2.1 (hS_odd x hxS).2.2
      refine ⟨(x - 257) / 2, Finset.mem_image.mpr ⟨x, hxW, rfl⟩, fun w' hw' heq => hnot ?_⟩
      exact Finset.mem_image.mpr ⟨257 + 2 * w', (hmemW w').mp hw', by omega⟩
    · intro c
      obtain ⟨az, haz, hnot⟩ := hnsAZ (514 + 2 * c)
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp haz
      have hxS := (Finset.mem_sdiff.mp hxA).1
      have hb := odd_coord_bij x (hS_odd x hxS).1 (hS_odd x hxS).2.1 (hS_odd x hxS).2.2
      refine ⟨(x - 257) / 2, Finset.mem_image.mpr ⟨x, hxA, rfl⟩, fun a' ha' heq => hnot ?_⟩
      exact Finset.mem_image.mpr ⟨257 + 2 * a', (hmemA a').mp ha', by omega⟩
    · intro d
      have hL : (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = d).card =
          (AZ.filter fun a => a + 2 * d ∈ WZ).card := by
        refine Finset.card_bij' (fun a _ => ((257 + 2 * a : ℕ) : ℤ)) (fun az _ => ((az.toNat - 257) / 2)) ?_ ?_ ?_ ?_
        · intro a ha
          obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨257 + 2 * a, (hmemA a).mp haA, rfl⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨257 + 2 * w, (hmemW w).mp hwW, by omega⟩
        · intro az haz
          obtain ⟨hazA, hazW⟩ := Finset.mem_filter.mp haz
          obtain ⟨ax, haxA, rfl⟩ := Finset.mem_image.mp hazA
          obtain ⟨wx, hwxW, hwxeq⟩ := Finset.mem_image.mp hazW
          have haxS := (Finset.mem_sdiff.mp haxA).1
          have hwxS := (Finset.mem_inter.mp hwxW).1
          have hba := odd_coord_bij ax (hS_odd ax haxS).1 (hS_odd ax haxS).2.1 (hS_odd ax haxS).2.2
          have hbw := odd_coord_bij wx (hS_odd wx hwxS).1 (hS_odd wx hwxS).2.1 (hS_odd wx hwxS).2.2
          have htn : (ax : ℤ).toNat = ax := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ax, haxA, by rw [htn]⟩,
            (wx - 257) / 2, Finset.mem_image.mpr ⟨wx, hwxW, rfl⟩, by rw [htn]; omega⟩
        · intro a _; have : ((257 + 2 * a : ℕ) : ℤ).toNat = 257 + 2 * a := by omega
          rw [this]; omega
        · intro az haz
          obtain ⟨hazA, _⟩ := Finset.mem_filter.mp haz
          obtain ⟨ax, haxA, rfl⟩ := Finset.mem_image.mp hazA
          have haxS := (Finset.mem_sdiff.mp haxA).1
          have hba := odd_coord_bij ax (hS_odd ax haxS).1 (hS_odd ax haxS).2.1 (hS_odd ax haxS).2.2
          have htn : (ax : ℤ).toNat = ax := by omega
          rw [htn]; omega
      have hR' : (A.filter fun (a : ℕ) => ∃ w ∈ W, (w : ℤ) - (a : ℤ) = shiftZ shNeg shAbs - d).card =
          (AZ.filter fun a => a + (s - 2 * d) ∈ WZ).card := by
        refine Finset.card_bij' (fun a _ => ((257 + 2 * a : ℕ) : ℤ)) (fun az _ => ((az.toNat - 257) / 2)) ?_ ?_ ?_ ?_
        · intro a ha
          obtain ⟨haA, w, hwW, heq⟩ := Finset.mem_filter.mp ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨257 + 2 * a, (hmemA a).mp haA, rfl⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨257 + 2 * w, (hmemW w).mp hwW, by omega⟩
        · intro az haz
          obtain ⟨hazA, hazW⟩ := Finset.mem_filter.mp haz
          obtain ⟨ax, haxA, rfl⟩ := Finset.mem_image.mp hazA
          obtain ⟨wx, hwxW, hwxeq⟩ := Finset.mem_image.mp hazW
          have haxS := (Finset.mem_sdiff.mp haxA).1
          have hwxS := (Finset.mem_inter.mp hwxW).1
          have hba := odd_coord_bij ax (hS_odd ax haxS).1 (hS_odd ax haxS).2.1 (hS_odd ax haxS).2.2
          have hbw := odd_coord_bij wx (hS_odd wx hwxS).1 (hS_odd wx hwxS).2.1 (hS_odd wx hwxS).2.2
          have htn : (ax : ℤ).toNat = ax := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ax, haxA, by rw [htn]⟩,
            (wx - 257) / 2, Finset.mem_image.mpr ⟨wx, hwxW, rfl⟩, by rw [htn]; omega⟩
        · intro a _; have : ((257 + 2 * a : ℕ) : ℤ).toNat = 257 + 2 * a := by omega
          rw [this]; omega
        · intro az haz
          obtain ⟨hazA, _⟩ := Finset.mem_filter.mp haz
          obtain ⟨ax, haxA, rfl⟩ := Finset.mem_image.mp hazA
          have haxS := (Finset.mem_sdiff.mp haxA).1
          have hba := odd_coord_bij ax (hS_odd ax haxS).1 (hS_odd ax haxS).2.1 (hS_odd ax haxS).2.2
          have htn : (ax : ℤ).toNat = ax := by omega
          rw [htn]; omega
      rw [hL, hR']
      exact hmixZ (2 * d)
    · rintro ⟨a, sg, hsg, hiff⟩
      apply hncong
      have hmemS' : ∀ k, k ∈ W ∪ A ↔ 257 + 2 * k ∈ S := by
        intro k
        rw [Finset.mem_union, hmemW, hmemA]
        constructor
        · rintro (h | h)
          · exact (Finset.mem_inter.mp h).1
          · exact (Finset.mem_sdiff.mp h).1
        · intro hS
          by_cases hT : 257 + 2 * k ∈ T
          · exact Or.inl (Finset.mem_inter.mpr ⟨hS, hT⟩)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hS, hT⟩)
      have hmemT' : ∀ k, k ∈ W ∪ shiftSet A shNeg shAbs ↔ 257 + 2 * k ∈ T := by
        intro k
        rw [Finset.mem_union, hmemW, hmemShA]
        constructor
        · rintro (h | h)
          · exact (Finset.mem_inter.mp h).2
          · exact (Finset.mem_sdiff.mp h).1
        · intro hT
          by_cases hS : 257 + 2 * k ∈ S
          · exact Or.inl (Finset.mem_inter.mpr ⟨hS, hT⟩)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hT, hS⟩)
      rcases hsg with rfl | rfl
      · refine ⟨2 * a, 1, Or.inl rfl, fun x => ?_⟩
        constructor
        · rintro ⟨y, hyS, rfl⟩
          have hb := odd_coord_bij y (hS_odd y hyS).1 (hS_odd y hyS).2.1 (hS_odd y hyS).2.2
          have hyWA : (y - 257) / 2 ∈ W ∪ A := (hmemS' _).mpr (by rwa [hb.2])
          obtain ⟨zk, hzkT, hzk⟩ := (hiff (a + 1 * ((y - 257) / 2 : ℕ))).mp ⟨_, hyWA, rfl⟩
          exact ⟨257 + 2 * zk, (hmemT' zk).mp hzkT, by omega⟩
        · rintro ⟨z, hzT, rfl⟩
          have hb := odd_coord_bij z (hT_odd z hzT).1 (hT_odd z hzT).2.1 (hT_odd z hzT).2.2
          have hzWT : (z - 257) / 2 ∈ W ∪ shiftSet A shNeg shAbs := (hmemT' _).mpr (by rwa [hb.2])
          obtain ⟨yk, hykS, hyk⟩ := (hiff (((z - 257) / 2 : ℕ) : ℤ)).mpr ⟨_, hzWT, rfl⟩
          exact ⟨257 + 2 * yk, (hmemS' yk).mp hykS, by omega⟩
      · refine ⟨514 + 2 * a, -1, Or.inr rfl, fun x => ?_⟩
        constructor
        · rintro ⟨y, hyS, rfl⟩
          have hb := odd_coord_bij y (hS_odd y hyS).1 (hS_odd y hyS).2.1 (hS_odd y hyS).2.2
          have hyWA : (y - 257) / 2 ∈ W ∪ A := (hmemS' _).mpr (by rwa [hb.2])
          obtain ⟨zk, hzkT, hzk⟩ := (hiff (a + (-1) * ((y - 257) / 2 : ℕ))).mp ⟨_, hyWA, rfl⟩
          exact ⟨257 + 2 * zk, (hmemT' zk).mp hzkT, by omega⟩
        · rintro ⟨z, hzT, rfl⟩
          have hb := odd_coord_bij z (hT_odd z hzT).1 (hT_odd z hzT).2.1 (hT_odd z hzT).2.2
          have hzWT : (z - 257) / 2 ∈ W ∪ shiftSet A shNeg shAbs := (hmemT' _).mpr (by rwa [hb.2])
          obtain ⟨yk, hykS, hyk⟩ := (hiff (((z - 257) / 2 : ℕ) : ℤ)).mpr ⟨_, hzWT, rfl⟩
          exact ⟨257 + 2 * yk, (hmemS' yk).mp hykS, by omega⟩
  have hWA_eq_S : W ∪ A = S.image (fun x => (x - 257) / 2) := by
    rw [← Finset.image_union, Finset.union_comm, Finset.sdiff_union_inter]
  have hWT_eq_T : W ∪ shiftSet A shNeg shAbs = T.image (fun x => (x - 257) / 2) := by
    ext k
    rw [Finset.mem_union, hmemW, hmemShA, Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact ⟨257 + 2 * k, (Finset.mem_inter.mp h).2, by omega⟩
      · exact ⟨257 + 2 * k, (Finset.mem_sdiff.mp h).1, by omega⟩
    · rintro ⟨x, hxT, rfl⟩
      have hb := odd_coord_bij x (hT_odd x hxT).1 (hT_odd x hxT).2.1 (hT_odd x hxT).2.2
      rw [hb.2]
      by_cases hxS : x ∈ S
      · exact Or.inl (Finset.mem_inter.mpr ⟨hxS, hxT⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩)
  have hcard_S : (W ∪ A).card = S.card := by
    rw [hWA_eq_S, Finset.card_image_of_injOn (hcoord_inj hS_odd)]
  have hsdiff_card : ∀ (X : Finset ℕ), X ⊆ GzI → (∀ x ∈ X, 256 ≤ x ∧ x < 512 ∧ Nat.mod x 2 = 1) →
      (X.image (fun x => (x - 257) / 2) \ maskSet B128).card =
        (X \ GzI.filter (fun x => (1024 - x).Prime)).card := by
    intro X hXI hXodd
    have hsub_eq : X.image (fun x => (x - 257) / 2) \ maskSet B128 =
        (X \ GzI.filter (fun x => (1024 - x).Prime)).image (fun x => (x - 257) / 2) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_image, mem_maskSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hxX, rfl⟩, hnotB⟩
        refine ⟨x, ⟨hxX, ?_⟩, rfl⟩
        rintro ⟨hxI, hp⟩
        have hiff := (B_mem_iff x hxI).mp hp
        have hb := odd_coord_bij x (hXodd x hxX).1 (hXodd x hxX).2.1 (hXodd x hxX).2.2
        exact hnotB ⟨hb.1, hiff.2⟩
      · rintro ⟨x, ⟨hxX, hnotP⟩, rfl⟩
        refine ⟨⟨x, hxX, rfl⟩, ?_⟩
        rintro ⟨_, htb⟩
        exact hnotP ⟨hXI hxX, (B_mem_iff x (hXI hxX)).mpr ⟨(hXodd x hxX).2.2, htb⟩⟩
    rw [hsub_eq]
    exact Finset.card_image_of_injOn ((hcoord_inj hXodd).mono (Finset.sdiff_subset))
  refine ⟨W, A, shNeg, shAbs, by unfold shiftZ at hshZ; omega, hv, hcard_S, ?_, ?_⟩
  · rw [hWA_eq_S]; exact hsdiff_card S hSI hS_odd
  · rw [hWT_eq_T]; exact hsdiff_card T hTI hT_odd

end Gz01
