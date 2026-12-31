import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Defs
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.UnipExp

noncomputable section
namespace ODesc
variable {k : Type} [Field k] {n : ℕ}

private theorem engelFlag {A : Type} [Ring A] [Algebra k A] [FiniteDimensional k A]
    (L : Submodule k A)
    (hb : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (hn : ∀ X ∈ L, IsNilpotent X) :
    ∃ R : Submodule k A, L ≤ R ∧ (∀ X ∈ R, ∀ Y ∈ R, X * Y ∈ R) ∧
      ∀ X ∈ R, IsNilpotent X := by
  let _ : LieRing (Module.End k A) := LieRing.ofAssociativeRing
  let f := Algebra.lmul k A
  let K : LieSubalgebra k (Module.End k A) :=
    { L.map f.toLinearMap with
      lie_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨_, hb x hx y hy, ?_⟩
        change f (x * y - y * x) = f x * f y - f y * f x
        rw [map_sub, map_mul, map_mul] }
  have hK : LieModule.IsNilpotent K A := by
    apply (LieModule.isNilpotent_iff_forall' (R := k) (L := K) (M := A)).mpr
    rintro ⟨_, x, hx, rfl⟩
    change IsNilpotent (f x)
    exact (hn x hx).map f
  let F := LieModule.lowerCentralSeries k K A
  have hf : Antitone F := LieModule.antitone_lowerCentralSeries k K A
  let R : Submodule k A :=
    { carrier := {x | ∀ i, ∀ a ∈ F i, x * a ∈ F (i + 1)}
      zero_mem' := (by intro i a _; rw [zero_mul]; exact (F _).zero_mem), add_mem' := by
        intro x y hx hy i a ha
        rw [add_mul]
        exact (F _).add_mem (hx i a ha) (hy i a ha)
      smul_mem' := by
        intro c x hx i a ha
        rw [smul_mul_assoc]
        exact (F _).smul_mem c (hx i a ha) }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x hx i a ha
    let y : K := ⟨f x, x, hx, rfl⟩
    change ⁅y, a⁆ ∈ LieModule.lowerCentralSeries k K A (i + 1)
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) ha
  · intro x hx y hy i a ha
    rw [mul_assoc]
    exact hx i _ (hf (Nat.le_succ i) (hy i a ha))
  · intro x hx
    obtain ⟨d, hd⟩ := LieModule.IsNilpotent.nilpotent k K A
    have hxpow : ∀ i, x ^ i ∈ F i := by
      intro i
      induction i with
      | zero => exact LieSubmodule.mem_top _
      | succ i ih => rw [pow_succ']; exact hx i _ ih
    refine ⟨d, ?_⟩
    have hm := hxpow d
    change x ^ d ∈ LieModule.lowerCentralSeries k K A d at hm
    rw [hd] at hm
    exact hm

private theorem invMem {A : Type} [Ring A] [Algebra k A] (R : Submodule k A)
    (hm : ∀ X ∈ R, ∀ Y ∈ R, X * Y ∈ R) (hn : ∀ X ∈ R, IsNilpotent X)
    (g : Aˣ) (hg : g.val - 1 ∈ R) : (↑(g⁻¹) : A) - 1 ∈ R := by
  obtain ⟨d, hd⟩ := hn _ hg
  have aux (m : ℕ) (a : A) (ha : a ∈ R) (hz : a * (g.val - 1)^m = 0) :
      a * (↑(g⁻¹) : A) ∈ R := by
    induction m generalizing a with
    | zero =>
      simp only [pow_zero, mul_one] at hz
      rw [hz, zero_mul]
      exact R.zero_mem
    | succ m ih =>
      rw [pow_succ', ← mul_assoc] at hz
      have h := ih _ (hm _ ha _ hg) hz
      rw [mul_assoc, sub_mul, Units.mul_inv, one_mul, mul_sub, mul_one] at h
      simpa only [sub_sub_cancel] using R.sub_mem ha h
  have h := aux d _ hg (by rw [hd, mul_zero])
  rw [sub_mul, Units.mul_inv, one_mul] at h
  simpa using R.neg_mem h

private theorem radical (H : Subgroup (Mat k n)ˣ)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (R : Submodule k (Mat k n)) (hm : ∀ X ∈ R, ∀ Y ∈ R, X * Y ∈ R)
    (hn : ∀ X ∈ R, IsNilpotent X) (g : H)
    (hg : ∀ b : H, b.val.val * (g.val.val - 1) * (↑(b.val⁻¹) : Mat k n) ∈ R) :
    g = 1 := by
  let U : Subgroup H :=
    { carrier := {u | u.val.val - 1 ∈ R}
      one_mem' := by change (1 : Mat k n) - 1 ∈ R; rw [sub_self]; exact R.zero_mem
      mul_mem' := by
        intro a b ha hb
        change a.val.val - 1 ∈ R at ha
        change b.val.val - 1 ∈ R at hb
        change a.val.val * b.val.val - 1 ∈ R
        have h := R.add_mem (R.add_mem (hm _ ha _ hb) ha) hb
        convert h using 1
        noncomm_ring
      inv_mem' := by
        intro a ha
        exact invMem R hm hn a.val ha }
  have he := hr U.normalCore U.normalCore_normal (fun u => hn _ (U.normalCore_le u.property))
  have hmem : g ∈ U.normalCore := by
    intro b
    change b.val.val * g.val.val * (↑(b.val⁻¹) : Mat k n) - 1 ∈ R
    simpa only [mul_sub, mul_one, sub_mul, Units.mul_inv] using hg b
  rwa [he, Subgroup.mem_bot] at hmem

theorem unip {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (hr : ∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥)
    (L : Submodule k (Mat k n)) (hl : L ≤ alg H)
    (hi : ∀ g : H, ∀ X ∈ L, g.val.val * X * (↑(g.val⁻¹) : Mat k n) ∈ L)
    (hb : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (hn : ∀ X ∈ L, IsNilpotent X) : L = ⊥ := by
  obtain ⟨R, hL, hm, hR⟩ := engelFlag L hb hn
  apply eq_bot_iff.mpr
  intro X hx
  change X = 0
  by_contra hne
  obtain ⟨g, hg, f, d, hd⟩ := unipExp H hc X (hl hx) (hn X hx) hne
  apply hg
  apply radical H hr R hm hR
  intro b
  have ha (i : ℕ) : b.val.val * X^(i+1) * (↑(b.val⁻¹) : Mat k n) ∈ R := by
    induction i with
    | zero => rw [pow_one]; exact hL (hi b X hx)
    | succ i ih =>
      have hh := hm _ ih _ (hL (hi b X hx))
      rw [pow_succ X (i+1)]
      simpa only [mul_assoc, Units.inv_mul_cancel_left] using hh
  rw [hd, Finset.mul_sum, Finset.sum_mul]
  apply R.sum_mem
  intro i _
  rw [mul_smul_comm, smul_mul_assoc]
  exact R.smul_mem _ (ha i)

end ODesc
