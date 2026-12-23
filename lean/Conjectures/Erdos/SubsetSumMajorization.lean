import Mathlib

/- Exact concentration for sampling without replacement.
For context see H. T. Pham and L. Sauermann, arXiv:2602.15797v1,
Theorem 1.3 and Section 4. The exact comparison below is proved
independently. The binary tensor recursion computes a central nullity
in characteristic p. Retractions pass it to skew arrays and a filtered
diagonal perturbation compares that nullity to the desired count. -/

namespace PrimeLadder

open Module LinearMap

open scoped Classical

noncomputable section

variable {K V W X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

theorem dim_image [FiniteDimensional K V] (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K (S.map f) + finrank K (S ⊓ ker f : Submodule K V) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  exact h

theorem pow_smul {f : End K V} {v : V} {c : K} (h : f v = c • v) (n : ℕ) :
    (f ^ n) v = (c ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]

variable {p : ℕ} [Fact p.Prime]

variable [Module (ZMod p) V]

structure Ladder (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] where
  up : End (ZMod p) V
  wt : End (ZMod p) V

namespace Ladder

structure Graded (A : Ladder p V) : Prop where
  nil : A.up ^ p = 0
  raise : ∀ x, A.wt (A.up x) = A.up (A.wt x) + (2 : ZMod p) • A.up x

theorem Graded.shift {A : Ladder p V} (h : A.Graded) {c : ZMod p} {v : V}
    (hv : A.wt v = c • v) (j : ℕ) :
    A.wt ((A.up ^ j) v) = (c + 2 * (j : ZMod p)) • (A.up ^ j) v := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, h.raise, ih, map_smul, ← add_smul]
    push_cast
    ring_nf

theorem nz {j : ℕ} (h : 0 < j) (hj : j < p) : (j : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h hj

theorem Graded.weight_le [FiniteDimensional (ZMod p) V] {A : Ladder p V}
    (h : A.Graded) (hp : 2 < p) (c : ZMod p) (S : Submodule (ZMod p) V)
    (hs : ∀ x ∈ S, A.up x ∈ S) :
    finrank (ZMod p) (S ⊓ A.wt.eigenspace c : Submodule (ZMod p) V) ≤
      finrank (ZMod p) (S ⊓ ker A.up : Submodule (ZMod p) V) := by
  let U := S ⊓ A.wt.eigenspace c
  let L := ⨆ j : ℕ, U.map (A.up ^ j)
  have uL : U ≤ L := by
    intro v hv
    exact Submodule.mem_iSup_of_mem 0 (show v ∈ U.map (A.up ^ 0) from
      ⟨v, hv, by simp⟩)
  have lS : L ≤ S := by
    refine iSup_le fun j x hx => ?_
    obtain ⟨v,hv,rfl⟩ := hx
    clear uL
    induction j with
    | zero => simpa using hv.1
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hs _ ih
  have eL : L.map A.up ≤ L := by
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun j x hx => ?_
    obtain ⟨v,hv,rfl⟩ := hx
    exact Submodule.mem_iSup_of_mem (j + 1) (show A.up ((A.up ^ j) v) ∈
      U.map (A.up ^ (j+1)) from ⟨v, hv, by rw [pow_succ', mul_apply_eq_comp]⟩)
  let T := A.wt - c • (1 : End (ZMod p) V)
  have pe : L.map A.up ≤ (T ^ (p-1)).eigenspace 1 := by
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun j x hx => ?_
    obtain ⟨v,hv,rfl⟩ := hx
    rw [Submodule.mem_comap, End.mem_eigenspace_iff, one_smul,
      ← mul_apply_eq_comp A.up (A.up ^ j), ← pow_succ']
    by_cases hj : j + 1 < p
    · have he := h.shift (End.mem_eigenspace_iff.mp hv.2) (j+1)
      have hT : T ((A.up ^ (j+1)) v) =
          (2 * ((j+1 : ℕ) : ZMod p)) • (A.up ^ (j+1)) v := by
        simp [T, he, add_smul]
      rw [pow_smul hT, ZMod.pow_card_sub_one_eq_one, one_smul]
      exact mul_ne_zero (by simpa using nz (j := 2) (by decide) hp) (nz (by omega) hj)
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
      rw [hk, pow_add, h.nil, zero_mul, LinearMap.zero_apply, map_zero]
  have dis : U ⊓ L.map A.up = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have ex := End.mem_eigenspace_iff.mp (pe hx.2)
    have hz : T x = (0 : ZMod p) • x := by
      simp [T, End.mem_eigenspace_iff.mp hx.1.2]
    rw [pow_smul hz, zero_pow (by omega : p-1 ≠ 0), zero_smul, one_smul] at ex
    exact ex.symm
  have hd := U.finrank_sup_add_finrank_inf_eq (L.map A.up)
  rw [dis, finrank_bot] at hd
  have h₁ := Submodule.finrank_mono (sup_le uL eL)
  have h₂ := Submodule.finrank_mono (inf_le_inf_right (ker A.up) lS)
  have h₃ := dim_image A.up L
  change finrank (ZMod p) U ≤ _
  omega

variable [Module (ZMod p) W] [Module (ZMod p) X]

structure Split (A : Ladder p V) (B : Ladder p W) where
  put : V →ₗ[ZMod p] W
  get : W →ₗ[ZMod p] V
  ret : ∀ x, get (put x) = x
  put_up : ∀ x, put (A.up x) = B.up (put x)
  get_up : ∀ x, get (B.up x) = A.up (get x)
  put_wt : ∀ x, put (A.wt x) = B.wt (put x)
  get_wt : ∀ x, get (B.wt x) = A.wt (get x)

def Split.refl (A : Ladder p V) : Split A A where
  put := LinearMap.id
  get := LinearMap.id
  ret _ := rfl
  put_up _ := rfl
  get_up _ := rfl
  put_wt _ := rfl
  get_wt _ := rfl

def Split.trans {A : Ladder p V} {B : Ladder p W} {C : Ladder p X}
    (f : A.Split B) (g : B.Split C) : A.Split C where
  put := g.put.comp f.put
  get := f.get.comp g.get
  ret _ := by simp [g.ret, f.ret]
  put_up _ := by simp [f.put_up, g.put_up]
  get_up _ := by simp [g.get_up, f.get_up]
  put_wt _ := by simp [f.put_wt, g.put_wt]
  get_wt _ := by simp [g.get_wt, f.get_wt]

theorem Split.peak [FiniteDimensional (ZMod p) W] {A : Ladder p V} {B : Ladder p W}
    (f : A.Split B) (hp : 2 < p) (h : B.Graded)
    {c : ZMod p} (hc : finrank (ZMod p) (ker B.up) ≤ finrank (ZMod p) (B.wt.eigenspace c))
    (P : End (ZMod p) V) (hP : ∀ x, P (P x) = P x)
    (hu : ∀ x, P (A.up x) = A.up (P x))
    (hw : ∀ x, P (A.wt x) = A.wt (P x)) :
    finrank (ZMod p) (range P ⊓ ker A.up : Submodule (ZMod p) V) ≤
      finrank (ZMod p) (range P ⊓ A.wt.eigenspace c : Submodule (ZMod p) V) := by
  let Q := P.comp f.get
  have hS : ∀ x ∈ ker Q, B.up x ∈ ker Q := by
    intro x hx
    change P (f.get x) = 0 at hx
    change P (f.get (B.up x)) = 0
    rw [f.get_up, hu, hx, map_zero]
  have e1 : (ker B.up).map Q = range P ⊓ ker A.up := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨f.get x,rfl⟩, LinearMap.mem_ker.mpr ?_⟩
      change A.up (P (f.get x)) = 0
      rw [← hu, ← f.get_up, mem_ker.mp hx, map_zero, map_zero]
    · rintro ⟨⟨y,rfl⟩,hy⟩
      refine ⟨f.put (P y), mem_ker.mpr ?_, ?_⟩
      · rw [← f.put_up, mem_ker.mp hy, map_zero]
      · exact (congrArg P (f.ret (P y))).trans (hP y)
  have e2 : (B.wt.eigenspace c).map Q = range P ⊓ A.wt.eigenspace c := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨f.get x,rfl⟩, End.mem_eigenspace_iff.mpr ?_⟩
      change A.wt (P (f.get x)) = c • P (f.get x)
      rw [← hw, ← f.get_wt, End.mem_eigenspace_iff.mp hx, map_smul, map_smul]
    · rintro ⟨⟨y,rfl⟩,hy⟩
      refine ⟨f.put (P y), End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · rw [← f.put_wt, End.mem_eigenspace_iff.mp hy, map_smul]
      · exact (congrArg P (f.ret (P y))).trans (hP y)
  have hr := h.weight_le hp c (ker Q) hS
  have d1 := dim_image Q (ker B.up)
  have d2 := dim_image Q (B.wt.eigenspace c)
  rw [e1, inf_comm (ker B.up)] at d1
  rw [e2, inf_comm (B.wt.eigenspace c)] at d2
  omega

end Ladder

end

end PrimeLadder

namespace PrimeLadder.Ladder

open Module LinearMap

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def double (A : Ladder p V) : Ladder p (V × V) where
  up := {
    toFun x := (A.up x.1 + x.2, A.up x.2)
    map_add' x y := by simp [add_add_add_comm]
    map_smul' a x := by simp [smul_add] }
  wt := {
    toFun x := (A.wt x.1 + x.1, A.wt x.2 - x.2)
    map_add' x y := by simp [add_add_add_comm, add_sub_add_comm]
    map_smul' a x := by simp [smul_add, smul_sub] }

theorem double_up (A : Ladder p V) (x : V × V) :
    A.double.up x = (A.up x.1 + x.2, A.up x.2) := rfl

theorem double_wt (A : Ladder p V) (x : V × V) :
    A.double.wt x = (A.wt x.1 + x.1, A.wt x.2 - x.2) := rfl

theorem double_pow (A : Ladder p V) (i : ℕ) (x : V × V) :
    (A.double.up ^ (i+1)) x = ((A.up ^ (i+1)) x.1 +
      ((i+1 : ℕ) : ZMod p) • (A.up ^ i) x.2, (A.up ^ (i+1)) x.2) := by
  induction i with
  | zero => simp [double_up]
  | succ i ih =>
    rw [pow_succ' A.double.up, mul_apply_eq_comp, ih, double_up]
    simp only [map_add, map_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      pow_succ' A.up, mul_apply_eq_comp]
    simp only [add_assoc]

theorem Graded.double {A : Ladder p V} (h : A.Graded) : A.double.Graded where
  nil := by
    have hp := (Fact.out : Nat.Prime p).pos
    apply LinearMap.ext
    intro x
    have hm := double_pow A (p-1) x
    rw [Nat.sub_add_cancel hp, h.nil] at hm
    rw [hm]
    exact Prod.ext (by simp) (by simp)
  raise x := by
    simp only [double_up, double_wt, map_add, map_sub, h.raise, Prod.mk_add_mk, two_smul]
    apply Prod.ext <;> simp <;> abel

variable [FiniteDimensional (ZMod p) V]

theorem prod_dim (S T : Submodule (ZMod p) V) :
    finrank (ZMod p) (S.prod T) = finrank (ZMod p) S + finrank (ZMod p) T := by
  rw [(S.prodEquiv T).finrank_eq, finrank_prod]

def mult (A : Ladder p V) (c : ZMod p) : ℕ := finrank (ZMod p) (A.wt.eigenspace c)

theorem double_mult (A : Ladder p V) (c : ZMod p) :
    A.double.mult c = A.mult (c-1) + A.mult (c+1) := by
  unfold mult
  rw [← prod_dim]
  apply congrArg (fun U : Submodule (ZMod p) (V × V) => finrank (ZMod p) U)
  ext x
  rw [End.mem_eigenspace_iff, Submodule.mem_prod, End.mem_eigenspace_iff,
    End.mem_eigenspace_iff, double_wt, Prod.ext_iff]
  simp only [Prod.smul_fst, Prod.smul_snd, sub_smul, add_smul, one_smul]
  rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add]

def nullity (A : Ladder p V) (j : ℕ) := finrank (ZMod p) (ker (A.up ^ j))

theorem double_nullity (A : Ladder p V) (i : ℕ) (hi : i+1 < p) :
    A.double.nullity (i+1) ≤ A.nullity (i+2) + A.nullity i := by
  let z : ZMod p := (i+1 : ℕ)
  have hz : z ≠ 0 := nz (by omega) hi
  let F : End (ZMod p) (V × V) :=
    { toFun x := (x.1, A.up x.1 + z • x.2)
      map_add' x y := by simp [smul_add, add_add_add_comm]
      map_smul' a x := by simp [smul_add, smul_comm z a] }
  have hF : ker F = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨x,y⟩ h
    have he : (x, A.up x + z • y) = ((0 : V), (0 : V)) := h
    rw [Prod.mk.injEq] at he
    have hx := he.1
    simp [hx, hz] at he
    exact Prod.ext hx he
  let S := ker (A.double.up ^ (i+1))
  have hm : S.map F ≤ (ker (A.up ^ (i+2))).prod (ker (A.up ^ i)) := by
    rintro v ⟨x,hx,rfl⟩
    have he : (A.double.up ^ (i+1)) x = 0 := hx
    rw [double_pow, Prod.ext_iff] at he
    change (A.up ^ (i+1)) x.1 + z • (A.up ^ i) x.2 = 0 ∧ (A.up ^ (i+1)) x.2 = 0 at he
    rw [Submodule.mem_prod, mem_ker, mem_ker]
    constructor
    · change (A.up ^ (i+1+1)) x.1 = 0
      rw [pow_succ', mul_apply_eq_comp, eq_neg_of_add_eq_zero_left he.1,
        map_neg, map_smul, ← mul_apply_eq_comp, ← pow_succ', he.2, smul_zero, neg_zero]
    · change (A.up ^ i) (A.up x.1 + z • x.2) = 0
      rw [map_add, map_smul, ← mul_apply_eq_comp, ← pow_succ, he.1]
  have he := dim_image F S
  rw [hF, inf_bot_eq, finrank_bot, add_zero] at he
  have hd := Submodule.finrank_mono hm
  rw [he, prod_dim] at hd
  exact hd

def band (A : Ladder p V) (r : ZMod p) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, A.mult (r + 1 - (i : ZMod p) + 2 * j)

theorem double_band (A : Ladder p V) (r : ZMod p) (i : ℕ) :
    A.double.band r i = A.band (r-1) i + A.band (r+1) i := by
  unfold band
  simp_rw [double_mult, Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> congr 1 <;> ring

theorem band_rec (A : Ladder p V) (r : ZMod p) (i : ℕ) :
    A.double.band r (i+1) = A.band r (i+2) + A.band r i := by
  rw [double_band]
  have e1 : A.band r (i+2) = A.band (r-1) (i+1) + A.mult (r+i+1) := by
    unfold band
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have e2 : A.band (r+1) (i+1) = A.band r i + A.mult (r+i+1) := by
    unfold band
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [e1, e2]
  omega

structure BinaryBound (A : Ladder p V) (d : ℕ) : Prop extends A.Graded where
  full : ∀ c, finrank (ZMod p) V ≤ A.band c p
  window : ∀ r i : ℕ, r ≤ 1 → i ≤ p → (d+i) % 2 = (r+1) % 2 →
    A.nullity i ≤ A.band (r : ZMod p) i

theorem BinaryBound.double {A : Ladder p V} {d : ℕ} (h : A.BinaryBound d) :
    A.double.BinaryBound (d+1) := by
  have hf : ∀ c, finrank (ZMod p) (V × V) ≤ A.double.band c p := by
    intro c
    rw [double_band, finrank_prod]
    exact Nat.add_le_add (h.full _) (h.full _)
  refine ⟨h.toGraded.double, hf, ?_⟩
  intro r i hr hi hp
  rcases hi.eq_or_lt with rfl|hi
  · exact (Submodule.finrank_le _).trans (hf _)
  cases i with
  | zero => simp [nullity, band, show ker (1 : End (ZMod p) (V × V)) = ⊥ from ker_id]
  | succ i =>
    rw [band_rec]
    exact (A.double_nullity i hi).trans (Nat.add_le_add (h.window _ _ hr (by omega)
      (by omega)) (h.window _ _ hr (by omega) (by omega)))

def atom (p : ℕ) [Fact p.Prime] : Ladder p (ZMod p) := ⟨0,0⟩

theorem atom_term (c : ZMod p) (i j : ℕ) (hj : j < i)
    (he : c + 1 - (i : ZMod p) + 2 * j = 0) : 1 ≤ (atom p).band c i := by
  have hm : (atom p).mult 0 = 1 := by
    have ht : (atom p).wt.eigenspace 0 = ⊤ := by
      ext
      simp [atom]
    unfold mult
    rw [ht, finrank_top, finrank_self]
  unfold band
  have h := Finset.single_le_sum (f := fun j : ℕ => (atom p).mult
    (c + 1 - (i : ZMod p) + 2 * j)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  rw [he, hm] at h
  exact h

theorem atom_bound (hp : 2 < p) : (atom p).BinaryBound 0 := by
  refine ⟨⟨by simp [atom, zero_pow (by omega : p ≠ 0)], by simp [atom]⟩, ?_, ?_⟩
  · intro c
    rw [finrank_self]
    have h2 : (2 : ZMod p) ≠ 0 := by simpa using nz (j := 2) (by decide) hp
    let x := -(c+1) / 2
    apply atom_term _ _ x.val x.val_lt
    rw [ZMod.natCast_zmod_val]
    simp [x, mul_div_cancel₀ _ h2]
  · intro r i hr hi he
    rcases i with _|i
    · have hid : ker (1 : End (ZMod p) (ZMod p)) = ⊥ := by
        exact eq_bot_iff.mpr fun _ h => h
      unfold nullity
      rw [pow_zero, hid, finrank_bot]
      exact Nat.zero_le _
    apply le_trans (Submodule.finrank_le _)
    rw [finrank_self]
    let j := (i-r)/2
    apply atom_term _ _ j (by unfold j; omega)
    have e : (i+1 : ℕ) = r+1+2*j := by unfold j; omega
    rw [e]
    push_cast
    ring

omit [FiniteDimensional (ZMod p) V] in

theorem BinaryBound.peak {A : Ladder p V} {d : ℕ} (h : A.BinaryBound d) :
    finrank (ZMod p) (ker A.up) ≤ A.mult ((d % 2 : ℕ) : ZMod p) := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hm := h.window (d % 2) 1 (by omega) hp (by omega)
  unfold nullity at hm
  rw [pow_one] at hm
  simpa [band] using hm

variable {W : Type} [AddCommGroup W] [Module (ZMod p) W]

def Split.double {A : Ladder p V} {B : Ladder p W} (f : A.Split B) :
    A.double.Split B.double where
  put := f.put.prodMap f.put
  get := f.get.prodMap f.get
  ret x := by simp [f.ret]
  put_up x := by simp [double_up, f.put_up]
  get_up x := by simp [double_up, f.get_up]
  put_wt x := by simp [double_wt, f.put_wt]
  get_wt x := by simp [double_wt, f.get_wt]

def Covered (A : Ladder p V) (d : ℕ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module (ZMod p) X) (_ : FiniteDimensional (ZMod p) X)
    (C : Ladder p X), C.BinaryBound d ∧ Nonempty (A.Split C)

omit [FiniteDimensional (ZMod p) V] in

theorem Covered.retract {A : Ladder p V} {B : Ladder p W} {d : ℕ}
    (h : B.Covered d) (f : A.Split B) : A.Covered d := by
  obtain ⟨X, g, m, fX, C, hc, ⟨j⟩⟩ := h
  exact ⟨X, g, m, fX, C, hc, ⟨f.trans j⟩⟩

omit [FiniteDimensional (ZMod p) V] in

theorem Covered.double {A : Ladder p V} {d : ℕ}
    (h : A.Covered d) : A.double.Covered (d+1) := by
  obtain ⟨X, g, m, fX, C, hc, ⟨j⟩⟩ := h
  exact ⟨X × X, inferInstance, inferInstance, inferInstance, C.double, hc.double, ⟨j.double⟩⟩

theorem covered_atom (hp : 2 < p) : (atom p).Covered 0 :=
  ⟨ZMod p, inferInstance, inferInstance, inferInstance, atom p, atom_bound hp,
    ⟨Split.refl _⟩⟩

end

end PrimeLadder.Ladder

namespace PrimeLadder.Ladder

open Module LinearMap

open scoped Classical

noncomputable section

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def atZero (x : Fin n → V) (i : ℕ) : V := if h : i < n then x ⟨i,h⟩ else 0

@[simp] theorem at_val (x : Fin n → V) (i : Fin n) : atZero x i.val = x i := by
  simp [atZero]

@[simp] theorem at_last (x : Fin n → V) : atZero x n = 0 := by simp [atZero]

@[simp] theorem at_add (x y : Fin n → V) (i : ℕ) :
    atZero (x+y) i = atZero x i + atZero y i := by
  unfold atZero
  split <;> simp

@[simp] theorem at_smul (x : Fin n → V) (a : ZMod p) (i : ℕ) :
    atZero (a • x) i = a • atZero x i := by
  unfold atZero
  split <;> simp

def chain (A : Ladder p V) (n : ℕ) : Ladder p (Fin n → V) where
  up := {
    toFun x i := A.up (x i) + atZero x (i.val+1)
    map_add' x y := by ext; simp [add_add_add_comm]
    map_smul' a x := by ext; simp [smul_add] }
  wt := {
    toFun x i := A.wt (x i) + ((n : ZMod p) - 1 - 2*i.val) • x i
    map_add' x y := by ext; simp [smul_add, add_add_add_comm]
    map_smul' a x := by ext; simp [smul_comm _ a] }

theorem chain_up (A : Ladder p V) (x : Fin n → V) (i : Fin n) :
    (A.chain n).up x i = A.up (x i) + atZero x (i.val+1) := rfl

theorem chain_wt (A : Ladder p V) (x : Fin n → V) (i : Fin n) :
    (A.chain n).wt x i = A.wt (x i) + ((n : ZMod p) - 1 - 2*i.val) • x i := rfl

theorem at_up (A : Ladder p V) (x : Fin n → V) (i : ℕ) :
    atZero ((A.chain n).up x) i = A.up (atZero x i) + atZero x (i+1) := by
  by_cases h : i < n
  · simpa [atZero,h] using chain_up A x ⟨i,h⟩
  · simp [atZero,h, show ¬i+1<n by omega]

theorem at_wt (A : Ladder p V) (x : Fin n → V) (i : ℕ) :
    atZero ((A.chain n).wt x) i =
      A.wt (atZero x i) + ((n : ZMod p) - 1 - 2*i) • atZero x i := by
  by_cases h : i < n
  · simpa [atZero,h] using chain_wt A x ⟨i,h⟩
  · simp [atZero,h]

variable (p) in

def inject (n : ℕ) :
    (Fin (n+1) → V) →ₗ[ZMod p] (Fin n → V) × (Fin n → V) where
  toFun x := (fun i => ((n : ZMod p) - i.val) • x i.castSucc, fun i => x i.succ)
  map_add' x y := by ext <;> simp [smul_add]
  map_smul' a x := by ext <;> simp [smul_comm _ a]

variable (p) in

def assemble (n : ℕ) :
    (Fin n → V) × (Fin n → V) →ₗ[ZMod p] (Fin (n+1) → V) where
  toFun z := fun i => atZero z.1 i.val + (i.val : ZMod p) • atZero z.2 (i.val-1)
  map_add' x y := by ext; simp [smul_add, add_add_add_comm]
  map_smul' a x := by ext; simp [smul_add, smul_comm _ a]

theorem inj₁ (x : Fin (n+1) → V) (i : ℕ) :
    atZero (inject p n x).1 i = ((n : ZMod p) - i) • atZero x i := by
  by_cases h : i < n
  · simp [atZero, h, Nat.lt_succ_of_lt h, inject, Fin.castSucc]
  rcases (le_of_not_gt h).eq_or_lt with he|he
  · simp [← he]
  · simp [atZero, h, show ¬i<n+1 by omega]

theorem inj₂ (x : Fin (n+1) → V) (i : ℕ) :
    atZero (inject p n x).2 i = atZero x (i+1) := by
  by_cases h : i < n
  · simp [atZero, h, inject, Fin.succ]
  · simp [atZero, h]

theorem asm_at (x : (Fin n → V) × (Fin n → V)) (i : ℕ) :
    atZero (assemble p n x) i = atZero x.1 i + (i : ZMod p) • atZero x.2 (i-1) := by
  by_cases h : i < n+1
  · simp [atZero, h, assemble]
  · simp [atZero, h, show ¬i<n by omega, show ¬i-1<n by omega]

theorem asm_inj (x : Fin (n+1) → V) : assemble p n (inject p n x) = (n : ZMod p) • x := by
  funext i
  rw [← at_val (assemble p n _), asm_at, inj₁, inj₂, Pi.smul_apply]
  cases i using Fin.cases with
  | zero => simp [atZero, Fin.zero_eta]
  | succ i =>
    rw [Fin.val_succ, Nat.add_sub_cancel, ← add_smul, sub_add_cancel]
    exact congrArg _ (at_val x i.succ)

theorem at_ext {x y : Fin n → V} (h : ∀ i, atZero x i = atZero y i) : x = y := by
  funext i
  simpa using h i.val

@[simp] theorem at_sub (x y : Fin n → V) (i : ℕ) :
    atZero (x-y) i = atZero x i - atZero y i := by
  unfold atZero
  split <;> simp

theorem inject_up (A : Ladder p V) (x : Fin (n+1) → V) :
    inject p n ((A.chain (n+1)).up x) = (A.chain n).double.up (inject p n x) := by
  rw [double_up]
  apply Prod.ext <;> apply at_ext <;> intro i <;>
    simp only [inj₁, inj₂, at_up, at_add, map_smul, smul_add, Nat.cast_add, Nat.cast_one]
  module

theorem inject_wt (A : Ladder p V) (x : Fin (n+1) → V) :
    inject p n ((A.chain (n+1)).wt x) = (A.chain n).double.wt (inject p n x) := by
  rw [double_wt]
  apply Prod.ext <;> apply at_ext <;> intro i <;>
    simp only [inj₁, inj₂, at_wt, at_add, at_sub, map_smul, smul_add, Nat.cast_add, Nat.cast_one] <;>
    module

theorem assemble_up (A : Ladder p V) (x : (Fin n → V) × (Fin n → V)) :
    assemble p n ((A.chain n).double.up x) = (A.chain (n+1)).up (assemble p n x) := by
  rw [double_up]
  apply at_ext
  rintro (_|i) <;>
    simp only [asm_at, at_add, at_up, Nat.add_sub_cancel, map_add, map_smul, Nat.cast_add,
      Nat.cast_zero, Nat.cast_one] <;> module

theorem assemble_wt (A : Ladder p V) (x : (Fin n → V) × (Fin n → V)) :
    assemble p n ((A.chain n).double.wt x) = (A.chain (n+1)).wt (assemble p n x) := by
  rw [double_wt]
  apply at_ext
  rintro (_|i) <;>
    simp only [asm_at, at_add, at_sub, at_wt, Nat.add_sub_cancel, map_add, map_smul, Nat.cast_add,
      Nat.cast_zero, Nat.cast_one] <;> module

def splitNext (A : Ladder p V) (hn : 0 < n) (hnp : n < p) :
    (A.chain (n+1)).Split (A.chain n).double where
  put := inject p n
  get := (n : ZMod p)⁻¹ • assemble p n
  ret x := by
    rw [LinearMap.smul_apply, asm_inj, inv_smul_smul₀ (nz hn hnp)]
  put_up := inject_up A
  put_wt := inject_wt A
  get_up x := by rw [LinearMap.smul_apply, assemble_up, LinearMap.smul_apply, map_smul]
  get_wt x := by rw [LinearMap.smul_apply, assemble_wt, LinearMap.smul_apply, map_smul]

def splitFirst (A : Ladder p V) : (A.chain 1).Split A where
  put := LinearMap.proj 0
  get := { toFun x _ := x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  ret x := by funext i; exact congrArg x (Subsingleton.elim _ _)
  put_up x := by simp [chain_up]
  put_wt x := by simp [chain_wt]
  get_up x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [chain_up]
  get_wt x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [chain_wt]

theorem Covered.chain {A : Ladder p V} {d : ℕ} (h : A.Covered d)
    (hn : 0 < n) (hnp : n ≤ p) : (A.chain n).Covered (d+(n-1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _|n
    · exact h.retract A.splitFirst
    · have hb := (ih (by omega) (by omega)).double
      simpa [Nat.add_assoc] using hb.retract (A.splitNext (Nat.succ_pos n) (by omega))

end

end PrimeLadder.Ladder

namespace PrimeLadder

open Module LinearMap Finset

open scoped Classical

noncomputable section

abbrev Grid (n k m : ℕ) := (Fin k → Fin n) × Fin m

abbrev ArraySpace (p n k m : ℕ) := Grid n k m → ZMod p

namespace Grid

variable {p n k m : ℕ} [Fact p.Prime]

def degree (x : Grid n k m) : ℕ := x.2.val + ∑ i, (x.1 i).val

def level (p : ℕ) (x : Grid n k m) : ZMod p :=
  (m : ZMod p) - 1 - 2*x.2.val + ∑ i, ((n : ZMod p) - 1 - 2*(x.1 i).val)

def raiseAt (x : Grid n k m) (i : Fin k) (h : (x.1 i).val+1 < n) : Grid n k m :=
  (Function.update x.1 i ⟨(x.1 i).val+1,h⟩,x.2)

def raiseEnd (x : Grid n k m) (h : x.2.val+1 < m) : Grid n k m :=
  (x.1,⟨x.2.val+1,h⟩)

def step (v : ArraySpace p n k m) (x : Grid n k m) (i : Fin k) : ZMod p :=
  if h : (x.1 i).val+1 < n then v (raiseAt x i h) else 0

def tailStep (v : ArraySpace p n k m) (x : Grid n k m) : ZMod p :=
  if h : x.2.val+1 < m then v (raiseEnd x h) else 0

def box (p n k m : ℕ) [Fact p.Prime] : Ladder p (ArraySpace p n k m) where
  up := {
    toFun v x := tailStep v x + ∑ i, step v x i
    map_add' v w := by
      funext x
      have add : ∀ i, step (v+w) x i = step v x i + step w x i := by
        intro i; unfold step; split <;> simp
      have last : tailStep (v+w) x = tailStep v x + tailStep w x := by
        unfold tailStep; split <;> simp
      simp [add, last, sum_add_distrib, add_add_add_comm]
    map_smul' a v := by
      funext x
      have ha : ∀ i, step (a • v) x i = a * step v x i := by
        intro i; unfold step; split <;> simp
      have hl : tailStep (a • v) x = a * tailStep v x := by
        unfold tailStep; split <;> simp
      simp [ha,hl,mul_sum,mul_add] }
  wt := {
    toFun v x := level p x * v x
    map_add' v w := by funext x; simp [mul_add]
    map_smul' a v := by funext x; simp [mul_left_comm] }

theorem up_apply (v : ArraySpace p n k m) (x : Grid n k m) :
    (box p n k m).up v x = tailStep v x + ∑ i, step v x i := rfl

theorem wt_apply (v : ArraySpace p n k m) (x : Grid n k m) :
    (box p n k m).wt v x = level p x * v x := rfl

def head (i : Fin n) (x : Grid n k m) : Grid n (k+1) m :=
  (Fin.cons i x.1,x.2)

def rest (x : Grid n (k+1) m) : Grid n k m := (fun j => x.1 j.succ,x.2)

@[simp] theorem head_rest (x : Grid n (k+1) m) : head (x.1 0) (rest x) = x := by
  ext i
  · cases i using Fin.cases <;> simp [head,rest]
  · rfl

@[simp] theorem rest_head (i : Fin n) (x : Grid n k m) : rest (head i x) = x := by
  ext j
  · simp [head,rest]
  · rfl

theorem raise_head (v : ArraySpace p n (k+1) m) (i : Fin n) (x : Grid n k m) (j : Fin k) :
    step v (head i x) j.succ = step (fun y => v (head i y)) x j := by
  unfold step
  have he : (head i x).1 j.succ = x.1 j := by simp [head]
  split <;> split
  · congr 1
    ext t
    · cases t using Fin.cases with
      | zero => simp [raiseAt,head]
      | succ t =>
        by_cases h : t = j <;> simp [h,raiseAt,head]
    · rfl
  all_goals first | rfl | exfalso; omega

theorem step_zero (v : ArraySpace p n (k+1) m) (i : Fin n) (x : Grid n k m) :
    step v (head i x) 0 = Ladder.atZero (fun j y => v (head j y)) (i.val+1) x := by
  unfold step Ladder.atZero
  have he : (head i x).1 0 = i := by simp [head]
  split <;> split
  · congr 1
    ext t
    · cases t using Fin.cases <;> simp [head,raiseAt]
    · rfl
  all_goals first | rfl | exfalso; omega

def peel (p : ℕ) [Fact p.Prime] (n k m : ℕ) :
    ArraySpace p n (k+1) m ≃ₗ[ZMod p] (Fin n → ArraySpace p n k m) where
  toFun v i x := v (head i x)
  invFun v x := v (x.1 0) (rest x)
  left_inv v := by funext x; simp
  right_inv v := by
    funext i x
    change v ((head i x).1 0) (rest (head i x)) = v i x
    rw [rest_head]
    simp [head]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem peel_up (v : ArraySpace p n (k+1) m) :
    peel p n k m ((box p n (k+1) m).up v) =
      ((box p n k m).chain n).up (peel p n k m v) := by
  funext i x
  change (box p n (k+1) m).up v (head i x) = _
  rw [up_apply, Fin.sum_univ_succ, Ladder.chain_up, Pi.add_apply, up_apply]
  simp_rw [raise_head, step_zero]
  conv_lhs => rw [add_comm, add_assoc, add_comm (∑ i, _), add_comm]
  rfl

theorem peel_wt (v : ArraySpace p n (k+1) m) :
    peel p n k m ((box p n (k+1) m).wt v) =
      ((box p n k m).chain n).wt (peel p n k m v) := by
  funext i x
  change (box p n (k+1) m).wt v (head i x) = _
  rw [wt_apply, Ladder.chain_wt, Pi.add_apply, wt_apply, Pi.smul_apply, smul_eq_mul]
  change level p (head i x) * v (head i x) = level p x * v (head i x) + _ * v (head i x)
  rw [← add_mul]
  congr 1
  simp [level,head,Fin.sum_univ_succ]
  ring

def emptyWord (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    ArraySpace p n 0 m ≃ₗ[ZMod p] (Fin m → ZMod p) where
  toFun v j := v (Fin.elim0,j)
  invFun v x := v x.2
  left_inv v := by
    funext x
    change v (Fin.elim0,x.2) = v x
    congr 1
    exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem empty_up (v : ArraySpace p n 0 m) :
    emptyWord p n m ((box p n 0 m).up v) =
      ((Ladder.atom p).chain m).up (emptyWord p n m v) := by
  funext j
  change (box p n 0 m).up v (Fin.elim0,j) = _
  simp [up_apply, Ladder.chain_up,Ladder.atom,tailStep,Ladder.atZero,raiseEnd,emptyWord]

theorem empty_wt (v : ArraySpace p n 0 m) :
    emptyWord p n m ((box p n 0 m).wt v) =
      ((Ladder.atom p).chain m).wt (emptyWord p n m v) := by
  funext j
  change (box p n 0 m).wt v (Fin.elim0,j) = _
  simp [wt_apply,level,Ladder.chain_wt,Ladder.atom,emptyWord]

def splitOfEquiv {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] {A : Ladder p V} {B : Ladder p W}
    (f : V ≃ₗ[ZMod p] W) (e : ∀ x, f (A.up x) = B.up (f x))
    (w : ∀ x, f (A.wt x) = B.wt (f x)) : A.Split B where
  put := f
  get := f.symm
  ret := f.symm_apply_apply
  put_up := e
  get_up x := by
    apply f.injective
    change f (f.symm _) = f (A.up (f.symm x))
    rw [f.apply_symm_apply, e, f.apply_symm_apply]
  put_wt := w
  get_wt x := by
    apply f.injective
    change f (f.symm _) = f (A.wt (f.symm x))
    rw [f.apply_symm_apply, w, f.apply_symm_apply]

def height (n k m : ℕ) := k * (n-1) + (m-1)

theorem box_covered (hp : 2 < p) (hn : 0 < n) (hnp : n ≤ p) (hm : 0 < m)
    (hmp : m ≤ p) (k : ℕ) : (box p n k m).Covered (height n k m) := by
  induction k with
  | zero =>
    have h := (Ladder.covered_atom hp).chain hm hmp
    simp only [height,zero_mul,zero_add] at h ⊢
    exact h.retract (splitOfEquiv (emptyWord p n m) empty_up empty_wt)
  | succ k ih =>
    unfold height at *
    rw [Nat.succ_mul, Nat.add_right_comm]
    exact (ih.chain hn hnp).retract (splitOfEquiv (peel p n k m) peel_up peel_wt)

def charge (a : Fin n → ZMod p) (b : Fin m → ZMod p) (x : Grid n k m) :=
  b x.2 + ∑ i, a (x.1 i)

def perm (x : Grid n k m) (σ : Equiv.Perm (Fin k)) : Grid n k m := (x.1 ∘ σ,x.2)

@[simp] theorem perm_one (x : Grid n k m) : perm x 1 = x := rfl

theorem perm_mul (x : Grid n k m) (σ τ : Equiv.Perm (Fin k)) :
    perm x (σ * τ) = perm (perm x σ) τ := rfl

@[simp] theorem degree_perm (x : Grid n k m) (σ : Equiv.Perm (Fin k)) :
    degree (perm x σ) = degree x := by
  exact congrArg (x.2.val + ·) (Equiv.sum_comp σ fun i => (x.1 i).val)

@[simp] theorem level_perm (p : ℕ) (x : Grid n k m) (σ : Equiv.Perm (Fin k)) :
    level p (perm x σ) = level p x := by
  unfold level
  exact congrArg (_ + ·) (Equiv.sum_comp σ fun i => (n : ZMod p) - 1 - 2 * (x.1 i).val)

@[simp] theorem charge_perm (a : Fin n → ZMod p) (b : Fin m → ZMod p) (x : Grid n k m)
    (σ : Equiv.Perm (Fin k)) : charge a b (perm x σ) = charge a b x := by
  exact congrArg (b x.2 + ·) (Equiv.sum_comp σ fun i => a (x.1 i))

def act (p n m : ℕ) [Fact p.Prime] (σ : Equiv.Perm (Fin k)) :
    End (ZMod p) (ArraySpace p n k m) where
  toFun v x := v (perm x σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem act_apply (σ : Equiv.Perm (Fin k)) (v : ArraySpace p n k m) (x : Grid n k m) :
    act p n m σ v x = v (perm x σ) := rfl

theorem act_step (σ : Equiv.Perm (Fin k)) (v : ArraySpace p n k m) (x : Grid n k m) (i : Fin k) :
    step v (perm x σ) i = step (act p n m σ v) x (σ i) := by
  unfold step
  by_cases h : (x.1 (σ i)).val + 1 < n
  · have he : ((perm x σ).1 i).val + 1 < n := h
    rw [dite_eq_left he, dite_eq_left h, act_apply]
    congr 1
    apply Prod.ext
    · funext j
      by_cases e : j = i <;> simp [raiseAt,perm,e]
    · rfl
  · rw [dite_eq_right (show ¬((perm x σ).1 i).val+1 < n from h), dite_eq_right h]

theorem act_up (σ : Equiv.Perm (Fin k)) (v : ArraySpace p n k m) :
    act p n m σ ((box p n k m).up v) = (box p n k m).up (act p n m σ v) := by
  funext x
  simp only [act_apply, up_apply, act_step]
  rw [Equiv.sum_comp σ (step (act p n m σ v) x)]
  rfl

theorem act_wt (σ : Equiv.Perm (Fin k)) (v : ArraySpace p n k m) :
    act p n m σ ((box p n k m).wt v) = (box p n k m).wt (act p n m σ v) := by
  funext x
  simp only [act_apply, wt_apply, level_perm]

theorem degree_raiseAt (x : Grid n k m) (i : Fin k) (h) :
    degree (raiseAt x i h) = degree x + 1 := by
  unfold degree
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => (x.1 j).val) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, ((raiseAt x i h).1 j).val =
      ∑ j ∈ univ.erase i, (x.1 j).val := by
    apply sum_congr rfl
    intro j hj
    simp [raiseAt,(mem_erase.mp hj).1]
  rw [he]
  simp [raiseAt,add_assoc]

theorem degree_raiseEnd (x : Grid n k m) (h) :
    degree (raiseEnd x h) = degree x + 1 := by
  simp [degree, raiseEnd, Nat.add_right_comm]

end Grid

end

end PrimeLadder

namespace PrimeLadder.Grid

open Module LinearMap Finset Equiv

open scoped Classical

noncomputable section

variable {p n k m : ℕ} [Fact p.Prime]

def sg (p : ℕ) (σ : Perm (Fin k)) : ZMod p := ((Perm.sign σ : ℤ) : ZMod p)

@[simp] theorem sg_one (p k : ℕ) : sg p (1 : Perm (Fin k)) = 1 := by simp [sg]

theorem sg_mul (p : ℕ) (σ τ : Perm (Fin k)) : sg p (σ*τ) = sg p σ * sg p τ := by
  simp [sg]

theorem sg_sq (p : ℕ) (σ : Perm (Fin k)) : sg p σ * sg p σ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [sg,h]

theorem sg_swap (p : ℕ) {i j : Fin k} (h : i ≠ j) : sg p (Equiv.swap i j) = -1 := by
  simp [sg,Perm.sign_swap h]

def skew (v : ArraySpace p n k m) : Prop :=
  ∀ (x : Grid n k m) (σ : Perm (Fin k)), v (perm x σ) = sg p σ * v x

def project (p n k m : ℕ) [Fact p.Prime] : End (ZMod p) (ArraySpace p n k m) :=
  (k.factorial : ZMod p)⁻¹ • ∑ σ : Perm (Fin k), sg p σ • act p n m σ

theorem project_apply (v : ArraySpace p n k m) (x : Grid n k m) :
    project p n k m v x =
      (k.factorial : ZMod p)⁻¹ * ∑ σ : Perm (Fin k), sg p σ * v (perm x σ) := by
  simp [project,LinearMap.sum_apply,act_apply]

theorem project_skew (v : ArraySpace p n k m) : skew (project p n k m v) := by
  intro x τ
  rw [project_apply, project_apply, mul_left_comm]
  conv_rhs => rw [mul_sum]
  congr 1
  let f := fun σ : Perm (Fin k) => sg p τ * (sg p σ * v (perm x σ))
  change _ = ∑ σ, f σ
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) f]
  apply sum_congr rfl
  intro σ _
  change _ = sg p τ * (sg p (τ*σ) * v (perm x (τ*σ)))
  rw [sg_mul, perm_mul, ← mul_assoc, ← mul_assoc, sg_sq, one_mul]

theorem project_fixed {v : ArraySpace p n k m} (hp : k < p) (hv : skew v) :
    project p n k m v = v := by
  have hk : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : Nat.Prime p).dvd_factorial]
    exact not_le.mpr hp
  funext x
  rw [project_apply]
  unfold skew at hv
  simp_rw [hv, ← mul_assoc, sg_sq, one_mul]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hk]

theorem project_up (v : ArraySpace p n k m) :
    project p n k m ((box p n k m).up v) = (box p n k m).up (project p n k m v) := by
  simp only [project, LinearMap.smul_apply, LinearMap.sum_apply, act_up, map_smul, map_sum]

theorem project_wt (v : ArraySpace p n k m) :
    project p n k m ((box p n k m).wt v) = (box p n k m).wt (project p n k m v) := by
  simp only [project, LinearMap.smul_apply, LinearMap.sum_apply, act_wt, map_smul, map_sum]

theorem skew_from_range {v : ArraySpace p n k m} (hv : v ∈ LinearMap.range (project p n k m)) :
    skew v := by
  obtain ⟨w,rfl⟩ := hv
  exact project_skew _

theorem range_from_skew {v : ArraySpace p n k m} (hp : k < p) (h : skew v) :
    v ∈ LinearMap.range (project p n k m) := ⟨v,project_fixed hp h⟩

theorem skew_inj (hp : 2 < p) {v : ArraySpace p n k m} (h : skew v)
    (x : Grid n k m) (hx : v x ≠ 0) : Function.Injective x.1 := by
  intro i j hij
  by_contra hne
  have he : perm x (Equiv.swap i j) = x := by
    apply Prod.ext
    · funext l
      change x.1 (Equiv.swap i j l) = x.1 l
      by_cases hi : l = i
      · simpa [hi] using hij.symm
      by_cases hj : l = j
      · simpa [hj] using hij
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    · rfl
  have e := h x (Equiv.swap i j)
  rw [he, sg_swap p hne, neg_one_mul] at e
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using Ladder.nz (j := 2) (by decide) hp
  exact (mul_ne_zero h2 hx) (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)

theorem support_sorted (hp : 2 < p) {v : ArraySpace p n k m} (h : skew v)
    (x : Grid n k m) (hx : v x ≠ 0) :
    ∃ σ : Perm (Fin k), StrictMono (perm x σ).1 ∧ v (perm x σ) ≠ 0 := by
  let σ := Tuple.sort x.1
  refine ⟨σ, (Tuple.monotone_sort x.1).strictMono_of_injective
    ((skew_inj hp h x hx).comp σ.injective), ?_⟩
  rw [h x σ]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (sg_sq p σ)) hx

theorem strict_unique {f g : Fin k → Fin n} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ i, g i ∈ univ.image f) : g = f := by
  have he : (univ.image f).card = k := by
    rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  exact (orderEmbOfFin_unique he h hg).trans (orderEmbOfFin_unique he
    (fun i => mem_image_of_mem f (mem_univ i)) hf).symm

theorem perm_strict {x : Grid n k m} (hx : StrictMono x.1) (σ : Perm (Fin k))
    (hy : StrictMono (perm x σ).1) : σ = 1 := by
  have he := strict_unique hx hy (fun i => mem_image_of_mem x.1 (mem_univ (σ i)))
  ext i : 1
  exact hx.injective (congrFun he i)

abbrev Center (p n k m : ℕ) := { x : Grid n k m //
  StrictMono x.1 ∧ level p x = ((height n k m % 2 : ℕ) : ZMod p) }

theorem dim_level_le (hp : 2 < p) (n k m : ℕ) :
    finrank (ZMod p) (LinearMap.range (project p n k m) ⊓
      (box p n k m).wt.eigenspace ((height n k m % 2 : ℕ) : ZMod p) :
      Submodule (ZMod p) (ArraySpace p n k m)) ≤ Fintype.card (Center p n k m) := by
  let S := LinearMap.range (project p n k m) ⊓
    (box p n k m).wt.eigenspace ((height n k m % 2 : ℕ) : ZMod p)
  let F : S →ₗ[ZMod p] Center p n k m → ZMod p :=
    { toFun v x := v.val x.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hf : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun v hv => ?_
    apply Subtype.ext
    funext x
    by_contra hx
    obtain ⟨σ,hs,hn⟩ := support_sorted hp (skew_from_range v.property.1) x hx
    have hw := congrFun (End.mem_eigenspace_iff.mp v.property.2) (perm x σ)
    rw [wt_apply, Pi.smul_apply,smul_eq_mul] at hw
    exact hn (congrFun (LinearMap.mem_ker.mp hv)
      (⟨perm x σ, hs, mul_right_cancel₀ hn hw⟩ : Center p n k m))
  simpa using LinearMap.finrank_le_finrank_of_injective hf

theorem dim_up_le (hp : 2 < p) (hn : 0 < n) (hnp : n ≤ p) (hm : 0 < m)
    (hmp : m ≤ p) (hk : k < p) :
    finrank (ZMod p) (LinearMap.range (project p n k m) ⊓ ker (box p n k m).up :
      Submodule (ZMod p) (ArraySpace p n k m)) ≤ Fintype.card (Center p n k m) := by
  obtain ⟨X,gX,mX,fX,C,hC,⟨f⟩⟩ := box_covered hp hn hnp hm hmp k
  exact (f.peak hp hC.toGraded hC.peak (project p n k m)
    (fun _ => project_fixed hk (project_skew _)) project_up project_wt).trans (dim_level_le hp n k m)

end

end PrimeLadder.Grid

namespace PrimeLadder.Grid

open Module LinearMap Finset

open scoped Classical

noncomputable section

variable {p n k m : ℕ} [Fact p.Prime]

def deform (k : ℕ) (a : Fin n → ZMod p) (b : Fin m → ZMod p) :
    End (ZMod p) (ArraySpace p n k m) where
  toFun v x := (box p n k m).up v x + charge a b x * v x
  map_add' v w := by funext x; simp [mul_add,add_add_add_comm]
  map_smul' c v := by funext x; simp [mul_add,mul_left_comm]

theorem deform_apply (a : Fin n → ZMod p) (b : Fin m → ZMod p)
    (v : ArraySpace p n k m) (x : Grid n k m) :
    deform k a b v x = (box p n k m).up v x + charge a b x * v x := rfl

def part (p n k m d : ℕ) [Fact p.Prime] : End (ZMod p) (ArraySpace p n k m) where
  toFun v x := if degree x = d then v x else 0
  map_add' v w := by funext x; split <;> simp [*]
  map_smul' c v := by funext x; split <;> simp [*]

theorem part_apply (d : ℕ) (v : ArraySpace p n k m) (x : Grid n k m) :
    part p n k m d v x = if degree x = d then v x else 0 := rfl

theorem part_skew {v : ArraySpace p n k m} (h : skew v) (d : ℕ) :
    skew (part p n k m d v) := by
  intro x σ
  simp only [part_apply, degree_perm,h x σ]
  split <;> simp

theorem up_part (d : ℕ) (v : ArraySpace p n k m) (x : Grid n k m) :
    (box p n k m).up (part p n k m d v) x =
      if degree x + 1 = d then (box p n k m).up v x else 0 := by
  have hs : ∀ i, step (part p n k m d v) x i =
      if degree x + 1 = d then step v x i else 0 := by
    intro i
    unfold step
    split <;> simp [part_apply, degree_raiseAt]
  have ht : tailStep (part p n k m d v) x =
      if degree x + 1 = d then tailStep v x else 0 := by
    unfold tailStep
    split <;> simp [part_apply, degree_raiseEnd]
  simp only [up_apply, ht, hs]
  split <;> simp [*]

def fromDegree (S : Submodule (ZMod p) (ArraySpace p n k m)) (d : ℕ) :
    Submodule (ZMod p) (ArraySpace p n k m) := by
  refine ⟨⟨⟨{v | v ∈ S ∧ ∀ x : Grid n k m, degree x < d → v x = 0}, ?_⟩,
    ⟨S.zero_mem, fun _ _ => rfl⟩⟩, ?_⟩
  · rintro v w ⟨hv,h⟩ ⟨hw,g⟩
    exact ⟨S.add_mem hv hw, fun x hx => by simp [h x hx,g x hx]⟩
  · rintro c v ⟨hv,h⟩
    exact ⟨S.smul_mem c hv, fun x hx => by simp [h x hx]⟩

theorem from_succ (S : Submodule (ZMod p) (ArraySpace p n k m)) (d : ℕ) :
    fromDegree S (d+1) = fromDegree S d ⊓ ker (part p n k m d) := by
  ext v
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨⟨hs,fun x hx => h x (by omega)⟩,mem_ker.mpr ?_⟩
    funext x
    rw [part_apply]
    split
    · exact h x (by omega)
    · rfl
  · rintro ⟨⟨hs,h⟩,hk⟩
    refine ⟨hs,fun x hx => ?_⟩
    rcases (Nat.le_of_lt_succ hx).eq_or_lt with he|he
    · simpa [part_apply,he] using congrFun (mem_ker.mp hk) x
    exact h x he

theorem dim_slice (S : Submodule (ZMod p) (ArraySpace p n k m)) (d : ℕ) :
    finrank (ZMod p) ((fromDegree S d).map (part p n k m d)) +
      finrank (ZMod p) (fromDegree S (d+1)) = finrank (ZMod p) (fromDegree S d) := by
  rw [from_succ]
  exact dim_image _ _

theorem last_empty (S : Submodule (ZMod p) (ArraySpace p n k m)) :
    fromDegree S (m+k*n+1) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro v ⟨_,h⟩
  change v = 0
  funext x
  apply h
  have hs : ∑ i, (x.1 i).val ≤ k*n := by
    simpa using (sum_le_sum (s := univ) (f := fun i => (x.1 i).val)
      (g := fun _ => n) (fun i _ => (x.1 i).isLt.le))
  unfold degree
  omega

theorem dim_by_slices (S T : Submodule (ZMod p) (ArraySpace p n k m))
    (h : ∀ d, (fromDegree S d).map (part p n k m d) ≤
      (fromDegree T d).map (part p n k m d)) :
    finrank (ZMod p) S ≤ finrank (ZMod p) T := by
  have e : ∀ S : Submodule (ZMod p) (ArraySpace p n k m), fromDegree S 0 = S := by
    intro U
    exact le_antisymm (fun _ hv => hv.1) (fun _ hv => ⟨hv, fun _ ht => by omega⟩)
  have all : ∀ d, finrank (ZMod p) S + finrank (ZMod p) (fromDegree T d) ≤
      finrank (ZMod p) T + finrank (ZMod p) (fromDegree S d) := by
    intro d
    induction d with
    | zero => rw [e, e, add_comm]
    | succ i ih =>
      have hs := dim_slice S i
      have ht := dim_slice T i
      have hi := Submodule.finrank_mono (h i)
      omega
  have hm := all (m+k*n+1)
  rw [last_empty,last_empty] at hm
  exact Nat.le_of_add_le_add_right hm

theorem deform_bound (hk : k < p) (a : Fin n → ZMod p) (b : Fin m → ZMod p) :
    finrank (ZMod p) (LinearMap.range (project p n k m) ⊓ ker (deform k a b) :
      Submodule (ZMod p) (ArraySpace p n k m)) ≤
    finrank (ZMod p) (LinearMap.range (project p n k m) ⊓ ker (box p n k m).up :
      Submodule (ZMod p) (ArraySpace p n k m)) := by
  apply dim_by_slices
  rintro d _ ⟨v,⟨⟨hv,hk'⟩,hd⟩,rfl⟩
  refine ⟨part p n k m d v, ⟨⟨range_from_skew hk (part_skew (skew_from_range hv) d),
    mem_ker.mpr ?_⟩,?_⟩,?_⟩
  · funext x
    rw [up_part]
    split
    · have he := congrFun (mem_ker.mp hk') x
      rw [deform_apply,hd x (by omega),mul_zero,add_zero] at he
      exact he
    · rfl
  · intro x hx
    simp [part_apply,ne_of_lt hx]
  · funext x
    by_cases e : degree x = d <;> simp [part_apply,e]

def newton (a : Fin n → ZMod p) (u i : Fin n) : ZMod p :=
  ∏ j ∈ Iio i, (a u - a j)

theorem newton_zero (a : Fin n → ZMod p) {u i : Fin n} (h : u < i) :
    newton a u i = 0 := prod_eq_zero (mem_Iio.mpr h) (sub_self _)

theorem newton_diag {a : Fin n → ZMod p} (ha : Function.Injective a) (u : Fin n) :
    newton a u u ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (ha.ne (mem_Iio.mp hj).ne')

theorem newton_next (a : Fin n → ZMod p) (u i : Fin n) (hi : i.val+1 < n) :
    newton a u ⟨i.val+1,hi⟩ = (a u - a i) * newton a u i := by
  have he : Iio (⟨i.val+1,hi⟩ : Fin n) = insert i (Iio i) := by
    rw [insert_Iio]
    ext j
    rw [mem_Iio,mem_Iic]
    change j.val < i.val + 1 ↔ j.val ≤ i.val
    omega
  unfold newton
  rw [he,prod_insert (by simp)]

theorem newton_end (a : Fin n → ZMod p) (u i : Fin n) (hi : ¬ i.val+1 < n) :
    (a u - a i) * newton a u i = 0 := by
  rcases eq_or_ne u i with rfl|hne
  · simp
  rw [newton_zero a (by omega : u < i), mul_zero]

def column (a : Fin n → ZMod p) (b : Fin m → ZMod p) (x : Grid n k m) :
    ArraySpace p n k m := fun y =>
  newton b x.2 y.2 * ∏ i, newton a (x.1 i) (y.1 i)

theorem col_step (a : Fin n → ZMod p) (b : Fin m → ZMod p)
    (x y : Grid n k m) (i : Fin k) :
    step (column a b x) y i = (a (x.1 i) - a (y.1 i)) * column a b x y := by
  unfold step column
  rw [← mul_prod_erase _ (fun t => newton a (x.1 t) (y.1 t)) (mem_univ i)]
  split
  next h =>
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have he : ∏ t ∈ univ.erase i, newton a (x.1 t) ((raiseAt y i h).1 t) =
        ∏ t ∈ univ.erase i, newton a (x.1 t) (y.1 t) := by
      apply prod_congr rfl
      intro t ht
      simp [raiseAt,(mem_erase.mp ht).1]
    rw [he]
    simp only [raiseAt, Function.update_self, newton_next]
    ring
  next h =>
    rw [mul_left_comm, ← mul_assoc (a (x.1 i) - a (y.1 i)), newton_end _ _ _ h, zero_mul, mul_zero]

theorem col_tail (a : Fin n → ZMod p) (b : Fin m → ZMod p)
    (x y : Grid n k m) :
    tailStep (column a b x) y = (b x.2 - b y.2) * column a b x y := by
  unfold tailStep column
  rw [← mul_assoc]
  split
  next h => simp [raiseEnd, newton_next]
  next h => rw [newton_end _ _ _ h, zero_mul]

theorem col_eigen (a : Fin n → ZMod p) (b : Fin m → ZMod p)
    (x : Grid n k m) : deform k a b (column a b x) = charge a b x • column a b x := by
  funext y
  simp only [deform_apply, up_apply, col_tail, col_step, ← sum_mul, sum_sub_distrib,
    Pi.smul_apply, smul_eq_mul, charge]
  ring

theorem deform_project (a : Fin n → ZMod p) (b : Fin m → ZMod p)
    (v : ArraySpace p n k m) :
    deform k a b (project p n k m v) = project p n k m (deform k a b v) := by
  funext y
  rw [deform_apply, ← project_up]
  simp only [project_apply, deform_apply, charge_perm]
  rw [mul_left_comm (charge a b y), ← mul_add, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem col_triangle (a : Fin n → ZMod p) (b : Fin m → ZMod p)
    {x y : Grid n k m} (hd : degree x ≤ degree y) (h : column a b x y ≠ 0) : y = x := by
  have hj : y.2 ≤ x.2 := by
    by_contra! he
    exact h (by simp [column,newton_zero b he])
  have hl : ∀ i, (y.1 i).val ≤ (x.1 i).val := by
    intro i
    by_contra! he
    have e : ∏ t, newton a (x.1 t) (y.1 t) = 0 :=
      prod_eq_zero (mem_univ i) (newton_zero a he)
    exact h (by simp [column,e])
  unfold degree at hd
  apply Prod.ext
  · funext i
    apply Fin.ext
    apply (hl i).eq_of_not_lt
    intro he
    have hh := sum_lt_sum (s := univ) (fun i _ => hl i) ⟨i,mem_univ i,he⟩
    omega
  · have hh := sum_le_sum (s := univ) fun i _ => hl i
    omega

theorem projected_diag {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    (ha : Function.Injective a) (hb : Function.Injective b) (hk : k < p)
    (x : Grid n k m) (hx : StrictMono x.1) :
    project p n k m (column a b x) x ≠ 0 := by
  have hfact : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,(Fact.out : Nat.Prime p).dvd_factorial]
    exact not_le.mpr hk
  rw [project_apply,sum_eq_single (1 : Equiv.Perm (Fin k))]
  · rw [sg_one,perm_one,one_mul]
    exact mul_ne_zero (inv_ne_zero hfact) (mul_ne_zero (newton_diag hb _)
      (prod_ne_zero_iff.mpr fun _ _ => newton_diag ha _))
  · intro σ _ hne
    suffices column a b x (perm x σ) = 0 by rw [this,mul_zero]
    by_contra hu
    have he := col_triangle a b (by rw [degree_perm] : degree x ≤ degree (perm x σ)) hu
    exact hne (perm_strict hx σ (by rw [he]; exact hx))
  · simp

theorem projected_tri {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    {x y : Grid n k m} (hx : StrictMono x.1) (hy : StrictMono y.1)
    (hd : degree x ≤ degree y) (hne : x ≠ y) : project p n k m (column a b x) y = 0 := by
  rw [project_apply]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro σ _
  suffices column a b x (perm y σ) = 0 by rw [this,mul_zero]
  by_contra hu
  have he := col_triangle a b (by rwa [degree_perm] : degree x ≤ degree (perm y σ)) hu
  have hs := perm_strict hy σ (by rw [he]; exact hx)
  rw [hs,perm_one] at he
  exact hne he.symm

theorem pivot_bound {I J : Type} [Fintype I] [Fintype J]
    (S : Submodule (ZMod p) (J → ZMod p)) (u : I → (J → ZMod p))
    (atRow : I → J) (d : I → ℕ) (hu : ∀ i, u i ∈ S) (hd : ∀ i, u i (atRow i) ≠ 0)
    (ht : ∀ i j, d j ≤ d i → j ≠ i → u j (atRow i) = 0) :
    Fintype.card I ≤ finrank (ZMod p) S := by
  let w : I → S := fun i => ⟨u i,hu i⟩
  suffices LinearIndependent (ZMod p) w from this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  obtain ⟨x,hx,hm⟩ := exists_max_image (univ.filter fun j => g j ≠ 0) d
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have he := congrArg (fun z : S => (z : J → ZMod p) (atRow x)) hg
  change (↑(∑ i, g i • w i) : J → ZMod p) (atRow x) = 0 at he
  rw [Submodule.coe_sum, Finset.sum_apply, sum_eq_single x] at he
  · exact mul_ne_zero (mem_filter.mp hx).2 (hd x) he
  · intro j _ hne
    change g j * u j (atRow x) = 0
    by_cases hj : g j = 0
    · exact mul_eq_zero_of_left hj _
    exact mul_eq_zero_of_right _ (ht x j (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)) hne)
  · simp

abbrev Picks (k : ℕ) (a : Fin n → ZMod p) (b : Fin m → ZMod p) :=
  { x : Grid n k m // StrictMono x.1 ∧ charge a b x = 0 }

theorem picks_le_dim {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    (ha : Function.Injective a) (hb : Function.Injective b) (hk : k < p) :
    Fintype.card (Picks k a b) ≤
      finrank (ZMod p) (LinearMap.range (project p n k m) ⊓ ker (deform k a b) :
        Submodule (ZMod p) (ArraySpace p n k m)) := by
  apply pivot_bound _ (fun x => project p n k m (column a b x.val))
    (fun x => x.val) (fun x => degree x.val)
  · intro i
    refine ⟨⟨column a b i.val,rfl⟩,mem_ker.mpr ?_⟩
    rw [deform_project,col_eigen,i.property.2,zero_smul,map_zero]
  · exact fun i => projected_diag ha hb hk i.val i.property.1
  · exact fun i j h hne => projected_tri j.property.1 i.property.1 h (Subtype.val_injective.ne hne)

theorem exact_concentration (hp : 2 < p) (hn : 0 < n) (hnp : n ≤ p) (hm : 0 < m)
    (hmp : m ≤ p) (hk : k < p) {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Fintype.card (Picks k a b) ≤ Fintype.card (Center p n k m) :=
  (picks_le_dim ha hb hk).trans ((deform_bound hk a b).trans
    (dim_up_le hp hn hnp hm hmp hk))

end

end PrimeLadder.Grid

namespace PrimeLadder

open Module Finset

open scoped Classical

noncomputable section

variable {p n k m : ℕ} [Fact p.Prime]

def hits (k : ℕ) (A T : Finset (ZMod p)) :=
  (A.powersetCard k).filter (fun s => (∑ x ∈ s, x) ∈ T)

namespace Grid

def sample (a : Fin n → ZMod p) (x : Grid n k m) := univ.image (a ∘ x.1)

theorem sample_sum {a : Fin n → ZMod p} (ha : Function.Injective a)
    {x : Grid n k m} (hx : StrictMono x.1) :
    ∑ i ∈ sample a x, i = ∑ i, a (x.1 i) := by
  unfold sample
  rw [sum_image (ha.comp hx.injective).injOn]
  rfl

theorem sample_mem {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    (ha : Function.Injective a) (x : Picks k a b) :
    sample a x.val ∈ hits k (univ.image a) (univ.image (fun j => -b j)) := by
  rw [hits,mem_filter,mem_powersetCard]
  refine ⟨⟨?_, ?_⟩,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem a (mem_univ _)
  · unfold sample
    rw [card_image_of_injective _ (ha.comp x.property.1.injective), card_univ, Fintype.card_fin]
  · rw [sample_sum ha x.property.1]
    exact mem_image.mpr ⟨x.val.2,mem_univ _,(eq_neg_of_add_eq_zero_right x.property.2).symm⟩

theorem sample_inj {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    (ha : Function.Injective a) (hb : Function.Injective b) {x y : Picks k a b}
    (he : sample a x.val = sample a y.val) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · refine strict_unique y.property.1 x.property.1 ?_
    intro i
    have h : a (x.val.1 i) ∈ sample a y.val := by
      rw [← he]
      exact mem_image_of_mem (a ∘ x.val.1) (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact mem_image.mpr ⟨j,mem_univ _,ha hj⟩
  · have eqs := congrArg (fun s : Finset (ZMod p) => ∑ i ∈ s, i) he
    change ∑ i ∈ sample a x.val, i = ∑ i ∈ sample a y.val, i at eqs
    rw [sample_sum ha x.property.1,sample_sum ha y.property.1] at eqs
    exact hb ((eq_neg_of_add_eq_zero_left x.property.2).trans
      ((congrArg Neg.neg eqs).trans (eq_neg_of_add_eq_zero_left y.property.2).symm))

theorem sample_surj {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    (ha : Function.Injective a) {s : Finset (ZMod p)}
    (hs : s ∈ hits k (univ.image a) (univ.image (fun j => -b j))) :
    ∃ x : Picks k a b, sample a x.val = s := by
  rw [hits,mem_filter,mem_powersetCard,mem_image] at hs
  obtain ⟨⟨hsub,hk⟩,j,_,hj⟩ := hs
  let t := univ.filter (fun i => a i ∈ s)
  have ht : t.image a = s := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hsub hz)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have hc : t.card = k := by rw [← card_image_of_injective t ha,ht,hk]
  let x : Grid n k m := (t.orderEmbOfFin hc,j)
  have hm : StrictMono x.1 := (t.orderEmbOfFin hc).strictMono
  have he : sample a x = s := by
    unfold sample
    rw [← image_image]
    exact (congrArg (fun u : Finset (Fin n) => u.image a) (t.image_orderEmbOfFin_univ hc)).trans ht
  refine ⟨⟨x,hm,?_⟩,he⟩
  unfold charge
  rw [← sample_sum ha hm,he,← hj]
  exact add_neg_cancel _

theorem picks_eq_hits {a : Fin n → ZMod p} {b : Fin m → ZMod p}
    (ha : Function.Injective a) (hb : Function.Injective b) (k : ℕ) :
    Fintype.card (Picks k a b) = (hits k (univ.image a) (univ.image (fun j => -b j))).card := by
  rw [← card_univ]
  refine card_bij (fun x _ => sample a x.val) (fun x _ => sample_mem ha x)
    (fun _ _ _ _ he => sample_inj ha hb he) ?_
  intro s hs
  obtain ⟨x,hx⟩ := sample_surj ha hs
  exact ⟨x,mem_univ _,hx⟩

def initial (p n : ℕ) : Finset (ZMod p) := (Finset.range n).image (fun i : ℕ => (i : ZMod p))

def window (p n k m : ℕ) : Finset (ZMod p) :=
  (Finset.range m).image (fun j : ℕ => ((height n k m / 2 : ℕ) : ZMod p) - (j : ZMod p))

theorem fin_image {α : Type} [DecidableEq α] (f : ℕ → α) (n : ℕ) :
    (univ.image (fun i : Fin n => f i.val)) = (Finset.range n).image f := by
  ext v
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩

theorem cast_inj (h : n ≤ p) : Function.Injective (fun i : Fin n => (i.val : ZMod p)) := by
  intro i j hij
  have h1 := congrArg ZMod.val hij
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le h),
    Nat.mod_eq_of_lt (j.isLt.trans_le h)] at h1
  exact Fin.ext h1

theorem level_eq (p : ℕ) (hn : 0 < n) (hm : 0 < m) (x : Grid n k m) :
    level p x = (height n k m : ZMod p) -
      2 * ((x.2.val : ZMod p) + ∑ i, ((x.1 i).val : ZMod p)) := by
  unfold level height
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub hm]
  ring

theorem centre_equiv (hp : 2 < p) (hn : 0 < n) (hm : 0 < m) (x : Grid n k m) :
    (level p x = ((height n k m % 2 : ℕ) : ZMod p)) ↔
      charge (fun i => (i.val : ZMod p))
        (fun j => (j.val : ZMod p) - ((height n k m / 2 : ℕ) : ZMod p)) x = 0 := by
  rw [level_eq p hn hm]
  unfold charge
  have e : ((height n k m % 2 : ℕ) : ZMod p) +
      2 * ((height n k m / 2 : ℕ) : ZMod p) = (height n k m : ZMod p) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : ZMod p)) (Nat.mod_add_div (height n k m) 2)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using Ladder.nz (j := 2) (by decide) hp
  rw [← e]
  constructor
  · intro h
    apply mul_left_cancel₀ h2
    linear_combination -h
  · intro h
    linear_combination -2*h

theorem centre_count (hp : 2 < p) (hn : 0 < n) (hm : 0 < m) (hnp : n ≤ p) (hmp : m ≤ p)
    (k : ℕ) :
    Fintype.card (Center p n k m) = (hits k (initial p n) (window p n k m)).card := by
  let a := fun i : Fin n => (i.val : ZMod p)
  let b := fun j : Fin m => (j.val : ZMod p) - ((height n k m / 2 : ℕ) : ZMod p)
  have hb : Function.Injective b := fun _ _ e => cast_inj hmp (sub_left_inj.mp e)
  have h : Center p n k m = Picks k a b := by
    unfold Center Picks
    congr 1
    funext x
    exact propext (and_congr_right fun _ => centre_equiv hp hn hm x)
  have he : Fintype.card (Center p n k m) = Fintype.card (Picks k a b) :=
    Fintype.card_congr (Equiv.cast h)
  rw [he,picks_eq_hits (cast_inj hnp) hb]
  unfold initial window b
  simp_rw [neg_sub]
  rw [← fin_image,← fin_image]

omit [Fact p.Prime] in

theorem listed (A : Finset (ZMod p)) :
    ∃ a : Fin A.card → ZMod p, Function.Injective a ∧ univ.image a = A := by
  let a := fun i : Fin A.card => (A.equivFin.symm i).val
  refine ⟨a, Subtype.val_injective.comp A.equivFin.symm.injective, ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (A.equivFin.symm i).property
  intro hx
  refine mem_image.mpr ⟨A.equivFin ⟨x,hx⟩,mem_univ _,?_⟩
  simp [a]

theorem field_bound (hp : 2 < p) (k : ℕ) (A T : Finset (ZMod p))
    (hn : 0 < A.card) (hm : 0 < T.card) (hk : k < p) :
    (hits k A T).card ≤
      (hits k (initial p A.card) (window p A.card k T.card)).card := by
  obtain ⟨a,ha,ea⟩ := listed A
  obtain ⟨t,ht,et⟩ := listed T
  have hnp : A.card ≤ p := (card_le_univ A).trans (ZMod.card p).le
  have hmp : T.card ≤ p := (card_le_univ T).trans (ZMod.card p).le
  have hb : Function.Injective (fun i => -t i) := fun _ _ h => ht (neg_inj.mp h)
  have h := exact_concentration hp hn hnp hm hmp hk ha hb
  rw [picks_eq_hits ha hb,centre_count hp hn hm hnp hmp,ea] at h
  simpa only [neg_neg,et] using h

theorem initial_inj (h : n ≤ p) :
    Set.InjOn (fun i : ℕ => (i : ZMod p)) (↑(Finset.range n) : Set ℕ) := by
  intro i hi j hj he
  exact congrArg Fin.val (cast_inj h (show ((⟨i,mem_range.mp hi⟩ : Fin n).val : ZMod p) =
    ((⟨j,mem_range.mp hj⟩ : Fin n).val : ZMod p) from he))

theorem initial_card (h : n ≤ p) : (initial p n).card = n := by
  rw [initial, card_image_of_injOn (initial_inj h),card_range]

theorem initial_full (h : n ≤ p) (hm : 0 < m) :
    ∑ x ∈ initial p n, x ∈ window p n n m := by
  unfold window initial
  rw [sum_image (initial_inj h), ← Nat.cast_sum, sum_range_id]
  refine mem_image.mpr ⟨(m-1)/2, mem_range.mpr (by omega), ?_⟩
  unfold height
  obtain ⟨b,hb⟩ := Nat.two_dvd_mul_sub_one n
  rw [hb, Nat.mul_add_div (by decide : 2 > 0), Nat.mul_div_cancel_left _ (by decide : 2 > 0),
    Nat.cast_add, add_sub_cancel_right]

end Grid

open Grid

theorem subset_concentration (hp : 2 < p) (A T : Finset (ZMod p)) (k : ℕ) :
    (hits k A T).card ≤
      (hits k (initial p A.card) (window p A.card k T.card)).card := by
  have hn : A.card ≤ p := (card_le_univ A).trans (ZMod.card p).le
  by_cases ht : T.card = 0
  · rw [card_eq_zero.mp ht]
    simp [hits]
  rcases lt_trichotomy k A.card with hk|rfl|hk
  · exact field_bound hp k A T (by omega) (by omega) (by omega)
  · apply (card_filter_le _ _).trans
    rw [powersetCard_self,card_singleton]
    apply Nat.succ_le_of_lt
    apply card_pos.mpr
    refine ⟨initial p A.card,?_⟩
    rw [hits,mem_filter,mem_powersetCard]
    exact ⟨⟨Subset.rfl,initial_card hn⟩,initial_full hn (by omega)⟩
  · simp [hits, powersetCard_eq_empty.mpr hk]

end

end PrimeLadder

theorem Conjectures.Erdos.SubsetSumMajorization : (by
  classical
  exact
    ∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → ∀ (A T : Finset (ZMod p)) (k : ℕ),
      let n := A.card
      let m := T.card
      let D := k * (n - 1) + (m - 1)
      let I := (Finset.range n).image (fun i : ℕ => (i : ZMod p))
      let W := (Finset.range m).image (fun j : ℕ => ((D / 2 : ℕ) : ZMod p) - (j : ZMod p))
      ((A.powersetCard k).filter (fun s => (∑ x ∈ s, x) ∈ T)).card ≤
        ((I.powersetCard k).filter (fun s => (∑ x ∈ s, x) ∈ W)).card) := by
  intro p _ hp A T k
  exact PrimeLadder.subset_concentration hp A T k
