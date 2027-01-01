import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Position

/- Inlined from the local atk_lang_v2_p1W/Weyl.lean. -/
namespace ConstantTerm
open Matrix AdelicHN GlobalSeries
open scoped Matrix Classical
noncomputable section

variable {A F : Type} [CommRing A] [Field F] {φ : F →+* A} {m : ℕ}

def weyl (m : ℕ) (A : Type) [CommRing A] : Big m A :=
  ⟨block 0 1 1 0,block 0 1 1 0,
    by rw [block_mul]; simp [block_one],
    by rw [block_mul]; simp [block_one]⟩

lemma weyl_inv : (weyl m A)⁻¹ = weyl m A := Units.ext rfl

lemma weyl_sq : weyl m A * weyl m A = 1 := by
  exact (congrArg (weyl m A * ·) weyl_inv.symm).trans (mul_inv_cancel _)

lemma weyl_pair (x y : GlobalSeries.H m A) :
    weyl m A * pair x y = pair y x * weyl m A := by
  apply Units.ext
  change block 0 1 1 0 * block x.val 0 0 y.val = block y.val 0 0 x.val * block 0 1 1 0
  rw [block_mul,block_mul]
  simp

lemma map_weyl (φ : F →+* A) :
    GeneralLinearGroup.map φ (weyl m F) = weyl m A := by
  apply Units.ext
  change (block (0 : Mat m F) 1 1 0).map φ = block 0 1 1 0
  ext i j
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [Matrix.map_apply,bll,blh,bhl,bhh,Matrix.one_apply,apply_ite φ,map_zero,map_one,Matrix.zero_apply]

lemma weyl_rat : weyl m A ∈ rationals φ (m+m) := ⟨_,map_weyl φ⟩

lemma no_weyl [Nontrivial A] [NeZero m] : weyl m A ∉ Para m A := by
  intro h
  have e : (weyl m A).val (hi 0) (lo 0) = 0 :=
    (para_test.mp h) (by simp [parts,lo,hi,NeZero.pos m])
  change (block 0 1 1 (0 : Mat m A)) (hi 0) (lo 0) = 0 at e
  rw [bhl,Matrix.one_apply_eq] at e
  exact one_ne_zero e

lemma transversal {u : Big m A} (hu : u ∈ radical A (m+m) m)
    (he : weyl m A * u * weyl m A ∈ Para m A) : u = 1 := by
  obtain ⟨X,hX⟩ := unipotent hu
  have z : X = 0 := by
    ext i j
    have h : (weyl m A * u * weyl m A).val (hi i) (lo j) = 0 :=
      (para_test.mp he) (by simp only [parts,hi,lo,Fin.val_natAdd,Fin.val_castAdd]; split_ifs <;> omega)
    rw [Units.val_mul,Units.val_mul,hX] at h
    change (block (0 : Mat m A) 1 1 0 * block 1 X 0 1 * block 0 1 1 0 : Mat (m+m) A) (hi i) (lo j) = 0 at h
    rw [block_mul,block_mul,bhl] at h
    simpa using h
  exact Units.ext (hX.trans (by rw [z,block_one]; rfl))

lemma open_factor [Nontrivial A] {a : Big m A}
    (hr : a ∈ rationals φ (m+m)) (ha : a * weyl m A ∈ Para m A) :
    ∃ n ∈ radical A (m+m) m, n ∈ rationals φ (m+m) ∧
      ∃ p ∈ Para m A ⊓ rationals φ (m+m), a = n * weyl m A * p := by
  obtain ⟨x,y,u,hx,hy,hu,e⟩ := rational_para
    (show a * weyl m A ∈ Para m A ⊓ rationals φ (m+m) from ⟨ha,Subgroup.mul_mem _ hr weyl_rat⟩)
  let n := pair x y * u * (pair x y)⁻¹
  have e' : n = a * weyl m A * (pair x y)⁻¹ := by unfold n; rw [← e]
  refine ⟨n,pair_conj _ _ hu,?_,pair y x,⟨levi_le (pair_mem _ _),pair_rat hy hx⟩,?_⟩
  · rw [e']
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hr weyl_rat) (Subgroup.inv_mem _ (pair_rat hx hy))
  · rw [e',mul_assoc,weyl_pair,← mul_assoc,inv_mul_cancel_right,mul_assoc,weyl_sq,mul_one]

abbrev closedClass (φ : F →+* A) (m : ℕ) :=
  tag (rationals φ (m+m)) (Para m A) (radical A (m+m) m) (QuotientGroup.mk (1 : rationals φ (m+m)))

abbrev openClass (φ : F →+* A) (m : ℕ) :=
  tag (rationals φ (m+m)) (Para m A) (radical A (m+m) m)
    (QuotientGroup.mk (⟨weyl m A,weyl_rat⟩ : rationals φ (m+m)))

end
end ConstantTerm

/- Inlined from the local atk_lang_v2_p1W/Bruhat.lean. -/
namespace ConstantTerm
open AdelicHN GlobalSeries Matrix Position Unfold
open scoped Classical Matrix
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {φ : F →+* A} {m : ℕ}
  {K : Subgroup (Big m A)} {f : Big m A → ℂ}

abbrev Mid (A : Type) [CommRing A] (m : ℕ) := radical A (m+m) m
abbrev midTag (φ : F →+* A) (m : ℕ) :=
  tag (rationals φ (m+m)) (Para m A) (Mid A m)
abbrev midIndex (φ : F →+* A) (m : ℕ) := I (rationals φ (m+m)) (Para m A)
abbrev midClass (φ : F →+* A) (m : ℕ) := Class (rationals φ (m+m)) (Para m A) (Mid A m)
abbrev principal (φ : F →+* A) (m : ℕ) : midIndex φ m :=
  QuotientGroup.mk (1 : rationals φ (m+m))

lemma in_closed {i : midIndex φ m} :
    midTag φ m i = closedClass φ m ↔ i = principal φ m := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  obtain ⟨b,hb⟩ := from_class (c := closedClass φ m) (d := 1) rfl
    (⟨i,h⟩ : Fiber _ _ _ _)
  change i = QuotientGroup.mk (b.val * 1) at hb
  rw [hb,mul_one,principal]
  symm
  apply QuotientGroup.eq.mpr
  rw [inv_one,one_mul]
  exact ⟨radical_para b.property,b.val.property⟩

lemma open_ne_closed [NeZero m] [Nontrivial A] (φ : F →+* A) : openClass φ m ≠ closedClass φ m := by
  intro h
  have he := (in_closed (i := QuotientGroup.mk (⟨weyl m A,weyl_rat⟩ : rationals φ (m+m)))).mp h
  have h1 := QuotientGroup.eq.mp he.symm
  rw [inv_one,one_mul] at h1
  exact no_weyl h1.1

lemma is_open [Nontrivial A] (d : rationals φ (m+m))
    (h : d.val * weyl m A ∈ Para m A) :
    midTag φ m (QuotientGroup.mk d) = openClass φ m := by
  let Γ := rationals φ (m+m)
  let w : Γ := ⟨weyl m A,weyl_rat⟩
  obtain ⟨n,hn,hγ,p,hp,e⟩ := open_factor d.property h
  let b : (Mid A m).subgroupOf Γ := ⟨⟨n,hγ⟩,hn⟩
  apply Quotient.sound
  refine ⟨b,?_⟩
  change (QuotientGroup.mk (b.val*w) : midIndex φ m) = QuotientGroup.mk d
  apply QuotientGroup.eq.mpr
  change (n * weyl m A)⁻¹ * d.val ∈ Para m A ⊓ Γ
  rw [e,inv_mul_cancel_left]
  exact hp

lemma open_frame {a : Big m F} (h : Frame a m 0 m) : a * weyl m F ∈ Para m F := by
  apply Subgroup.subset_closure
  intro i l hii hl
  rw [Units.val_mul,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  rcases cases_fin x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rcases cases_fin l with ⟨l,rfl⟩|⟨l,rfl⟩
    · change a.val i (lo x) * block 0 1 1 (0 : Mat m F) (lo x) (lo l) = 0
      rw [bll,Matrix.zero_apply,mul_zero]
    · exact (Nat.not_lt.mpr (Nat.le_add_right _ _) hl).elim
  · rw [h.entry _ _ hii (Or.inr ⟨Nat.le_add_right _ _,(hi x).isLt⟩),zero_mul]

theorem intermediate [Nontrivial A] (hf : Seed φ K f) (hfin : FiniteSmall φ K)
    (c : midClass φ m) (h1 : c ≠ closedClass φ m) (h2 : c ≠ openClass φ m)
    (g : Big m A) [Finite (J (rationals φ (m+m)) K (Mid A m) g)] :
    avgSum (rationals φ (m+m)) (Mid A m) K
      (part (rationals φ (m+m)) (Para m A) (Mid A m) f c) g = 0 := by
  obtain ⟨a,j,k,h,e⟩ := representative (Nat.le_add_right m m) c
  have hj := h.hj
  have hk := h.sum
  by_cases h0 : j = 0
  · subst j
    have : k = m := by omega
    subst k
    apply False.elim
    apply h2
    rw [← e]
    apply is_open
    have he := map_para (open_frame h) φ
    rw [map_mul,map_weyl] at he
    exact he
  by_cases hm : j = m
  · subst j
    apply False.elim
    apply h1
    rw [← e]
    apply in_closed.mpr
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_one,one_mul]
    refine ⟨map_para ?_ φ,⟨a,rfl⟩⟩
    exact Subgroup.subset_closure (fun i l hi hl => h.entry i l hi (.inl hl))
  exact seed_vanish hf hfin h e false (show 1 ≤ j by omega) (show j < m by omega) g

lemma closed_part (hf : Seed φ K f) (x : Big m A) :
    part (rationals φ (m+m)) (Para m A) (Mid A m) f (closedClass φ m) x = f x := by
  let i : Fiber (rationals φ (m+m)) (Para m A) (Mid A m) (closedClass φ m) :=
    ⟨principal φ m,rfl⟩
  unfold part
  rw [tsum_eq_single i]
  · change atRep _ _ _ _ (QuotientGroup.mk (1 : rationals φ (m+m))) = _
    rw [atRep_mk hf.left,Subgroup.coe_one,inv_one,one_mul]
  · exact fun j hj => False.elim (hj (Subtype.ext (in_closed.mp j.property)))

def openTerm (φ : F →+* A) (K : Subgroup (Big m A)) (f : Big m A → ℂ) :=
  ct (rationals φ (m+m)) (Mid A m) K
    (part (rationals φ (m+m)) (Para m A) (Mid A m) f (openClass φ m))

theorem two_cells [NeZero m] [Nontrivial A] (hf : Seed φ K f) (hfin : FiniteSmall φ K)
    (g : Big m A) [Finite (J (rationals φ (m+m)) K (Mid A m) g)] :
    ct (rationals φ (m+m)) (Mid A m) K (eisen (rationals φ (m+m)) (Para m A) f) g =
      f g + openTerm φ K f g := by
  let Γ := rationals φ (m+m)
  let N := Mid A m
  let z := closedClass φ m
  let w := openClass φ m
  let F := fun c => avgSum Γ N K (part Γ (Para m A) N f c) g
  let S := ({z,w} : Finset (midClass φ m))
  have hs : ∀ i ∉ S, F i = 0 := by
    intro i hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    exact intermediate hf hfin _ hi.1 hi.2 g
  have e := (separate (N := N) (K := K) hf.summable g).unique
    (hasSum_sum_of_ne_finset_zero (f := F) (s := S) hs)
  have hn : (Nat.card (J Γ K N g) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have ez : F z = (Nat.card (J Γ K N g) : ℂ) * f g := by
    let := Fintype.ofFinite (J Γ K N g)
    unfold F avgSum
    rw [tsum_fintype,Nat.card_eq_fintype_card]
    have ce (j : J Γ K N g) : part Γ (Para m A) N f z (j.out.val*g) = f g :=
      (closed_part hf _).trans (hf.inv _ j.out.property g)
    simp [ce]
  have hzw : z ≠ w := (open_ne_closed φ).symm
  rw [show S = {z,w} from rfl,Finset.sum_pair hzw,ez] at e
  change (Nat.card (J Γ K N g) : ℂ)⁻¹ * avgSum Γ N K (eisen Γ (Para m A) f) g =
    f g + (Nat.card (J Γ K N g) : ℂ)⁻¹ * F w
  rw [e,mul_add,inv_mul_cancel_left₀ hn]

end
end ConstantTerm
