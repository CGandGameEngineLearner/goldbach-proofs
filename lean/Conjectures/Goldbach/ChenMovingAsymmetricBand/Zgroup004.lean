import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup003

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ColumnRelation
section
open Finset
namespace ChenMoving.Box

def cube (U : ℕ) := Icc (-(U:ℤ)) U

theorem mem_cube {x : ℤ} {U : ℕ} : x ∈ cube U ↔ |x|≤(U:ℤ) := by
  rw [cube,mem_Icc,abs_le]

theorem card_cube (U : ℕ) : (cube U).card = 2*U+1 := by
  rw [cube,Int.card_Icc]
  omega

theorem cube_abs (k : ℤ) : |k| = (k.natAbs:ℤ) := (Int.natCast_natAbs k).symm

theorem abs_of_dvd_nonzero {x y : ℤ} (hx : x ∣ y) (hy : y ≠ 0) : |x|≤|y| := by
  rw [cube_abs,cube_abs]
  exact Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero hx hy)

namespace Mat

def flipCols (C : Mat) : Mat := ⟨C.b,C.a,C.d,C.c⟩
def flipRows (C : Mat) : Mat := ⟨C.c,C.d,C.a,C.b⟩

theorem flipCols_inj : Function.Injective flipCols :=
  Function.LeftInverse.injective (g:=flipCols) (fun _ => rfl)
theorem flipRows_inj : Function.Injective flipRows :=
  Function.LeftInverse.injective (g:=flipRows) (fun _ => rfl)
theorem det_flipCols (C : Mat) : C.flipCols.det = -C.det := by simp only [flipCols,det]; ring
theorem det_flipRows (C : Mat) : C.flipRows.det = -C.det := by simp only [flipRows,det]; ring

def linked (k : ℤ) (C D : Mat) := ∃ E : Mat, E.det=k*k ∧ C.mul E = D.smul k

theorem linked_of_rel {k : ℤ} {A B A' B' : Mat} (hA : A.det=k) (hA' : A'.det=k)
    (h : A.rel B = A'.rel B') : linked k (B.diff A) (B'.diff A') := by
  refine ⟨A.adj.mul A',?_,?_⟩
  · rw [det_mul,det_adj,hA,hA']
  · rw [cross_id h,hA']

theorem linked.flipRows {k : ℤ} {C D : Mat} (h : linked k C D) :
    linked k C.flipRows D.flipRows := by
  obtain ⟨E,hE,he⟩ := h
  exact ⟨E,hE,congrArg Mat.flipRows he⟩

theorem linked.flipCols {k : ℤ} {C D : Mat} (h : linked k C D) :
    linked k C.flipCols D.flipCols := by
  obtain ⟨E,hE,he⟩ := h
  refine ⟨E.flipCols.flipRows,by rw [det_flipRows,det_flipCols,neg_neg,hE],?_⟩
  rw [show C.flipCols.mul E.flipCols.flipRows = (C.mul E).flipCols from
    by apply Mat.ext <;> simp only [mul,Mat.flipCols,Mat.flipRows] <;> ring,he]
  rfl

def pivot (R S : ℕ) (C : Mat) :=
  C.a ≠ 0 ∧ |C.a|≤(R:ℤ) ∧ |C.b|≤|C.a| ∧ (R:ℤ)*|C.c| ≤ (S:ℤ)*|C.a|

theorem cross {k : ℤ} {C D E : Mat} (he : C.mul E = D.smul k) :
    k*(C.a*D.c-D.a*C.c) = C.det*E.c := by
  have h₁ : C.a*E.a+C.b*E.c=k*D.a := congrArg Mat.a he
  have h₂ : C.c*E.a+C.d*E.c=k*D.c := congrArg Mat.c he
  unfold det
  linear_combination C.c * h₁ - C.a * h₂

theorem parallel_entries {k : ℤ} {C D E : Mat} {R S : ℕ}
    (hk : k ≠ 0) (hp : pivot R S C) (hq : pivot R S D)
    (hE : E.det=k*k) (he : C.mul E = D.smul k) (hz : E.c = 0) :
    |E.a|≤|k*k| ∧ |E.d|≤|k*k| ∧ |E.b|≤2*|k*k| := by
  rw [det,hz,mul_zero,sub_zero] at hE
  have hu := mul_ne_zero hk hk
  have ha := abs_of_dvd_nonzero (show E.a∣k*k from ⟨E.d,hE.symm⟩) hu
  have hd := abs_of_dvd_nonzero (show E.d∣k*k from ⟨E.a,by rw [mul_comm E.d,hE]⟩) hu
  refine ⟨ha,hd,?_⟩
  have h₁ : C.a*E.a+C.b*E.c=k*D.a := congrArg Mat.a he
  have h₂ : C.a*E.b+C.b*E.d=k*D.b := congrArg Mat.b he
  rw [hz,mul_zero,add_zero] at h₁
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hp.1)
  rw [←abs_mul,eq_sub_of_add_eq h₂]
  calc
    _ ≤ |k*D.b|+|C.b*E.d| := abs_sub _ _
    _ ≤ |C.a| *|E.a|+|C.a| *|E.d| := by
      rw [←abs_mul C.a E.a,h₁,abs_mul,abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hq.2.2.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hp.2.2.1 (abs_nonneg _))
    _ ≤ |C.a| *|k*k|+|C.a| *|k*k| := add_le_add
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    _ = _ := by ring

end Mat
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Direction
section
open Finset
namespace ChenMoving.Box

theorem abs_cast_natAbs (k : ℤ) : |(k:ℝ)| = (k.natAbs:ℝ) := by
  rw [←Int.cast_abs,cube_abs,Int.cast_natCast]

theorem div_floor_le (r v : ℕ) (hv : v ≠ 0) :
    (r:ℝ)/(v:ℝ) ≤ ((r/v+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv))]
  exact_mod_cast Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hv)).mp (Nat.lt_succ_self (r/v)))

namespace Mat

noncomputable def slope (k t : ℤ) (R : ℕ) (C : Mat) : ℝ :=
  |(k:ℝ)| * R^2 * C.c / (|(t:ℝ)| * C.a)

noncomputable def bin (k t : ℤ) (R : ℕ) (C : Mat) : ℤ := ⌊slope k t R C⌋

theorem slope_bound {k t : ℤ} {R S : ℕ} {C : Mat}
    (ht : t≠0) (hc : pivot R S C) :
    |slope k t R C| ≤ |(k:ℝ)| * R*S / |(t:ℝ)| := by
  have ha : (C.a:ℝ)≠0 := by exact_mod_cast hc.1
  have ht' : (t:ℝ)≠0 := by exact_mod_cast ht
  have hrc : (R:ℝ)*|(C.c:ℝ)| ≤ S*|(C.a:ℝ)| := by exact_mod_cast hc.2.2.2
  unfold slope
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_abs,abs_abs,abs_of_nonneg (sq_nonneg (R:ℝ))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left hrc (show 0≤|(k:ℝ)| *R*|(t:ℝ)| by positivity)
  linarith only [h]

theorem bin_mem {k t : ℤ} {R S : ℕ} {C : Mat}
    (ht : t≠0) (hc : pivot R S C) :
    bin k t R C ∈ cube (k.natAbs*R*S/t.natAbs+1) := by
  have h := slope_bound (k:=k) ht hc
  rw [abs_cast_natAbs,abs_cast_natAbs] at h
  let n := k.natAbs*R*S/t.natAbs+1
  have hh : |slope k t R C| ≤ (n:ℝ) := h.trans (by
    simpa only [Nat.cast_mul] using div_floor_le (k.natAbs*R*S) t.natAbs (Int.natAbs_ne_zero.mpr ht))
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have h₁ := Int.floor_mono hl
  have h₂ := Int.floor_mono hu
  rw [← Int.cast_natCast,← Int.cast_neg,Int.floor_intCast] at h₁
  rw [Int.floor_natCast] at h₂
  exact mem_Icc.mpr ⟨h₁,h₂⟩

theorem bin_eq_forces_zero {k t : ℤ} {R S : ℕ} {C D E : Mat} (ht : t≠0)
    (hp : pivot R S C) (hq : pivot R S D) (hdet : C.det=t)
    (he : C.mul E=D.smul k) (hbin : bin k t R C=bin k t R D) : E.c=0 := by
  by_contra h
  have hC : (C.a:ℝ)≠0 := by exact_mod_cast hp.1
  have hD : (D.a:ℝ)≠0 := by exact_mod_cast hq.1
  have ht' : (t:ℝ)≠0 := by exact_mod_cast ht
  have hcross := cross he
  rw [hdet] at hcross
  have he' := abs_of_dvd_nonzero (show t ∣ k*(C.a*D.c-D.a*C.c) from ⟨E.c,hcross⟩)
    (hcross.symm ▸ mul_ne_zero ht h)
  have hreal : |(t:ℝ)| ≤ |(k:ℝ)| * |(C.c:ℝ)*D.a-D.c*C.a| := by
    rw [←abs_sub_comm,mul_comm (D.c:ℝ),mul_comm (C.c:ℝ),←abs_mul]
    exact_mod_cast he'
  have hprod : |(C.a:ℝ)| * |(D.a:ℝ)| ≤ (R:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hp.2.1) (by exact_mod_cast hq.2.1) (abs_nonneg _) (by positivity)
  apply not_le.mpr (Int.abs_sub_lt_one_of_floor_eq_floor (a:=slope k t R C) (b:=slope k t R D) hbin)
  rw [show slope k t R C - slope k t R D =
      |(k:ℝ)| * (R:ℝ)^2 * ((C.c:ℝ)*D.a-D.c*C.a) / (|(t:ℝ)| * (C.a:ℝ)*D.a) by
        unfold slope
        field_simp]
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_abs,abs_abs,abs_of_nonneg (sq_nonneg (R:ℝ)),
    one_le_div (by positivity)]
  have hmul := mul_le_mul hreal hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  linarith only [hmul]

end Mat
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Angles
section
open Finset
namespace ChenMoving.Box
namespace Mat

def parallelCost (k : ℤ) := (2*(k*k).natAbs+1)*((2*(2*(k*k).natAbs)+1)*(2*(k*k).natAbs+1))

theorem parallel_bound {k t : ℤ} {R S : ℕ} {U : Finset Mat}
    (hk : k≠0) (ht : t≠0)
    (hp : ∀ C ∈ U, pivot R S C) (hdet : ∀ C ∈ U, C.det=t)
    (hlink : ∀ C ∈ U, ∀ D ∈ U, linked k C D)
    (hbin : ∀ C ∈ U, ∀ D ∈ U, bin k t R C=bin k t R D) :
    U.card ≤ parallelCost k := by
  classical
  rcases U.eq_empty_or_nonempty with h|⟨C,hC⟩
  · simp [h]
  have hw (D : Mat) : ∃ E : Mat, D∈U → E.det=k*k ∧ C.mul E = D.smul k := by
    by_cases hD : D∈U
    · obtain ⟨E,hE⟩ := hlink C hC D hD
      exact ⟨E,fun _ => hE⟩
    · exact ⟨D,fun hh => (hD hh).elim⟩
  choose E hE using hw
  have hz (D : Mat) (hD : D∈U) : (E D).c=0 :=
    bin_eq_forces_zero ht (hp C hC) (hp D hD) (hdet C hC) (hE D hD).2 (hbin C hC D hD)
  let B := (k*k).natAbs
  let W := cube B ×ˢ (cube (2*B) ×ˢ cube B)
  let f := fun D => ((E D).a,(E D).b,(E D).d)
  have hW : W.card = parallelCost k := by simp only [W,B,card_product,card_cube,parallelCost]
  rw [←hW]
  apply card_le_card_of_injOn f
  · intro D hD
    obtain ⟨ha,hd,hb⟩ := parallel_entries hk (hp C hC) (hp D hD) (hE D hD).1 (hE D hD).2 (hz D hD)
    change f D ∈ W
    simp only [f,W,B,mem_product,mem_cube,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs]
    exact ⟨ha,hb,hd⟩
  · intro D hD D' hD' he
    change f D=f D' at he
    simp only [f,Prod.mk.injEq] at he
    have hed : E D = E D' := Mat.ext he.1 he.2.1 ((hz D hD).trans (hz D' hD').symm) he.2.2
    apply smul_inj hk
    rw [←(hE D hD).2,hed,(hE D' hD').2]

def angleCost (k t : ℤ) (R S : ℕ) := parallelCost k * (2*(k.natAbs*R*S/t.natAbs + 1)+1)

theorem pivot_count {k t : ℤ} {R S : ℕ} {U : Finset Mat}
    (hk : k≠0) (ht : t≠0)
    (hp : ∀ C ∈ U, pivot R S C) (hdet : ∀ C ∈ U, C.det=t)
    (hlink : ∀ C ∈ U, ∀ D ∈ U, linked k C D) :
    U.card ≤ angleCost k t R S := by
  classical
  have h := card_le_mul_card_image_of_maps_to (f:= bin k t R)
    (s:=U) (t:=cube (k.natAbs*R*S/t.natAbs + 1))
    (fun C hC => bin_mem ht (hp C hC)) (parallelCost k) (by
      intro b _
      exact parallel_bound hk ht (R:=R) (S:=S) (fun C hc => hp C (mem_filter.mp hc).1)
        (fun C hc => hdet C (mem_filter.mp hc).1)
        (fun C hc D hd => hlink C (mem_filter.mp hc).1 D (mem_filter.mp hd).1)
        (fun _ hc _ hd => (mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm))
  simpa only [card_cube,angleCost] using h

def rows (R S : ℕ) (C : Mat) :=
  |C.a| ≤ (R:ℤ) ∧ |C.b| ≤ (R:ℤ) ∧ |C.c| ≤ (S:ℤ) ∧ |C.d| ≤ (S:ℤ)

theorem choice_pivot {R S : ℕ} {C : Mat} (hr : rows R S C) (h : C.det≠0) :
    pivot R S C ∨ pivot R S C.flipCols ∨ pivot S R C.flipRows ∨ pivot S R C.flipRows.flipCols := by
  have hz₁ : C.a≠0 ∨ C.b≠0 := by
    by_contra! he
    exact h (by rw [det,he.1,he.2];ring)
  have hz₂ : C.c≠0 ∨ C.d≠0 := by
    by_contra! he
    exact h (by rw [det,he.1,he.2];ring)
  have hn {a b : ℤ} (hab : a≠0 ∨ b≠0) (hle : |b|≤|a|) : a≠0 := by
    intro ha
    rw [ha,abs_zero] at hle
    exact (hab.resolve_left (not_ne_iff.mpr ha)) (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  rcases le_total |C.b| |C.a| with h₁|h₁ <;> rcases le_total |C.d| |C.c| with h₂|h₂
  · rcases le_total ((R:ℤ)*|C.c|) ((S:ℤ)*|C.a|) with h₃|h₃
    · exact .inl ⟨hn hz₁ h₁,hr.1,h₁,h₃⟩
    · exact .inr (.inr (.inl ⟨hn hz₂ h₂,hr.2.2.1,h₂,h₃⟩))
  · rcases le_total ((R:ℤ)*|C.d|) ((S:ℤ)*|C.a|) with h₃|h₃
    · exact .inl ⟨hn hz₁ h₁,hr.1,h₁,(mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₃⟩
    · exact .inr (.inr (.inr ⟨hn hz₂.symm h₂,hr.2.2.2,h₂,(mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₃⟩))
  · rcases le_total ((R:ℤ)*|C.c|) ((S:ℤ)*|C.b|) with h₃|h₃
    · exact .inr (.inl ⟨hn hz₁.symm h₁,hr.2.1,h₁,(mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₃⟩)
    · exact .inr (.inr (.inl ⟨hn hz₂ h₂,hr.2.2.1,h₂,(mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₃⟩))
  · rcases le_total ((R:ℤ)*|C.d|) ((S:ℤ)*|C.b|) with h₃|h₃
    · exact .inr (.inl ⟨hn hz₁.symm h₁,hr.2.1,h₁,h₃⟩)
    · exact .inr (.inr (.inr ⟨hn hz₂.symm h₂,hr.2.2.2,h₂,h₃⟩))

end Mat
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DetFiber
section
open Finset
open scoped Classical
namespace ChenMoving.Box.Mat

theorem pivot_map {k u : ℤ} {R S : ℕ} {U : Finset Mat} (f : Mat → Mat) (hf : Function.Injective f)
    (hk : k≠0) (hu : u≠0) (hdet : ∀ C ∈ U, (f C).det=u)
    (hlink : ∀ C ∈ U, ∀ D ∈ U, linked k (f C) (f D)) :
    (U.filter (fun C => pivot R S (f C))).card ≤ angleCost k u R S := by
  rw [←card_image_of_injective _ hf]
  apply pivot_count hk hu
  · intro D hd
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hc).2
  · intro D hd
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hd
    exact hdet C (mem_filter.mp hc).1
  · intro A ha B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    exact hlink C (mem_filter.mp hc).1 D (mem_filter.mp hd).1

theorem linked_count {k t : ℤ} {R S : ℕ} {U : Finset Mat}
    (hk : k≠0) (ht : t≠0)
    (hb : ∀ C ∈ U, rows R S C) (hdet : ∀ C ∈ U, C.det=t)
    (hlink : ∀ C ∈ U, ∀ D ∈ U, linked k C D) :
    U.card ≤ 4*angleCost k t R S := by
  let A := U.filter (pivot R S)
  let B := U.filter (fun C => pivot R S C.flipCols)
  let C := U.filter (fun C => pivot S R C.flipRows)
  let D := U.filter (fun C => pivot S R C.flipRows.flipCols)
  have ha : A.card ≤ angleCost k t R S :=
    pivot_map (fun x => x) (fun _ _ h => h) hk ht hdet hlink
  have hb' : B.card ≤ angleCost k (-t) R S :=
    pivot_map flipCols flipCols_inj hk (neg_ne_zero.mpr ht)
      (fun x hx => by rw [det_flipCols,hdet x hx]) (fun x hx y hy => (hlink x hx y hy).flipCols)
  have hc : C.card ≤ angleCost k (-t) S R :=
    pivot_map flipRows flipRows_inj hk (neg_ne_zero.mpr ht)
      (fun x hx => by rw [det_flipRows,hdet x hx]) (fun x hx y hy => (hlink x hx y hy).flipRows)
  have hd : D.card ≤ angleCost k t S R :=
    pivot_map (fun x => x.flipRows.flipCols) (flipCols_inj.comp flipRows_inj) hk ht
      (fun x hx => by rw [det_flipCols,det_flipRows,neg_neg,hdet x hx])
      (fun x hx y hy => (hlink x hx y hy).flipRows.flipCols)
  have hsub : U ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro x hx
    simp only [A,B,C,D,mem_union,mem_filter,hx,true_and]
    exact or_assoc.mpr (choice_pivot (hb x hx) ((hdet x hx).symm ▸ ht))
  have htot := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le C D)))
  have hswap : angleCost k t S R = angleCost k t R S := by
    unfold angleCost; rw [mul_right_comm k.natAbs]
  simp only [show ∀ r s, angleCost k (-t) r s=angleCost k t r s by
    intro r s; simp only [angleCost,Int.natAbs_neg],hswap] at hb' hc hd
  omega

def delta (p : Mat × Mat) := p.2.diff p.1
def label (p : Mat × Mat) := p.1.rel p.2

theorem fiber_bound {k t : ℤ} {R S : ℕ} {U : Finset (Mat × Mat)}
    (hk : k≠0) (ht : t≠0)
    (hA : ∀ p ∈ U, p.1.det=k)
    (hb : ∀ p ∈ U, rows R S (delta p)) (hdet : ∀ p ∈ U, (delta p).det=t)
    (hl : ∀ p ∈ U, ∀ q ∈ U, label p=label q) :
    U.card ≤ 4*angleCost k t R S := by
  have hi : Set.InjOn delta (↑U) := by
    intro p hp q hq h
    exact pair_inj ((hA p hp).trans (hA q hq).symm)
      (by rw [hA p hp];exact hk) (by change (delta p).det ≠ 0; rw [hdet p hp];exact ht)
      (hl p hp q hq) h
  rw [←card_image_of_injOn hi]
  apply linked_count hk ht
  · intro C hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact hb p hp
  · intro C hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact hdet p hp
  · intro C hc D hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact linked_of_rel (hA p hp) (hA q hq) (hl p hp q hq)

end ChenMoving.Box.Mat
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LabelCount
section
open Finset
open scoped Classical
namespace ChenMoving.Box

theorem range_of_abs {U : Finset ℤ} {M : ℕ} (h : ∀ x ∈ U, |x| ≤ M) :
    U.card ≤ 2*M+1 :=
  (card_le_card (show U ⊆ cube M from fun x hx => mem_cube.mpr (h x hx))).trans_eq (card_cube M)

theorem int_divisor_count {U : Finset ℤ} {z : ℤ} (hz : z ≠ 0) (h : ∀ x ∈ U, x ∣ z) :
    U.card ≤ 2*z.natAbs.divisors.card := by
  apply card_le_mul_card_image_of_maps_to (f:=Int.natAbs)
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (h x hx),Int.natAbs_ne_zero.mpr hz⟩
  · intro y _
    have hsub : (U.filter (fun x => x.natAbs=y)) ⊆ {(y:ℤ),-↑y} := by
      intro x hx
      simpa only [mem_insert,mem_singleton] using Int.natAbs_eq_iff.mp (mem_filter.mp hx).2
    exact (card_le_card hsub).trans (by simpa using card_insert_le (y:ℤ) {-↑y})

namespace Mat

def factor (k t p : ℤ) := p*(-t-p)-t*k

def tauBound (m D : ℕ) : Prop := ∀ n : ℕ, n ≤ m → n.divisors.card ≤ D

def costArg (L Z : ℕ) (k : ℤ) := L*(Z+L)+Z*k.natAbs

theorem factor_bound {k t p : ℤ} {L Z : ℕ} (hp : |p|≤(L:ℤ)) (ht : |t|≤(Z:ℤ)) :
    (factor k t p).natAbs ≤ costArg L Z k := by
  apply Int.ofNat_le.mp
  unfold costArg
  push_cast
  have h : |-t-p|≤(Z:ℤ)+L :=
    (abs_sub _ _).trans (add_le_add (by rwa [abs_neg]) hp)
  unfold factor
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hp h (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _))

theorem label_at_pin {k t p : ℤ} {U : Finset Mat} (ht : ∀ M ∈ U, M.tr = -t)
    (hd : ∀ M ∈ U, M.det=t*k) (hp : ∀ M ∈ U, M.a=p)
    (hne : ∀ M ∈ U, M.b≠0 ∧ M.c≠0) :
    U.card ≤ 2*(factor k t p).natAbs.divisors.card := by
  have he (M : Mat) (hM : M∈U) : M.d= -t-p := by
    have := ht M hM
    rw [tr,hp M hM] at this; omega
  have hf (M : Mat) (hM : M∈U) : M.b*M.c=factor k t p := by
    have := hd M hM
    rw [det,hp M hM,he M hM] at this
    unfold factor; omega
  have hinj : Set.InjOn Mat.b (↑U) := by
    intro M hM N hN hh
    have h : M.b=N.b := hh
    have hc : M.c=N.c := by
      apply mul_left_cancel₀ (hne M hM).1
      rw [hf M hM,h,hf N hN]
    exact Mat.ext ((hp M hM).trans (hp N hN).symm) h hc ((he M hM).trans (he N hN).symm)
  rcases U.eq_empty_or_nonempty with hu|⟨M,hM⟩
  · simp [hu]
  rw [←card_image_of_injOn hinj]
  apply int_divisor_count
  · rw [←hf M hM]; exact mul_ne_zero (hne M hM).1 (hne M hM).2
  · intro x hx
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hx
    exact ⟨N.c,(hf N hN).symm⟩

theorem labels {k t : ℤ} {U : Finset Mat} {L Z D : ℕ}
    (hτ : tauBound (costArg L Z k) D) (hz : |t|≤(Z:ℤ))
    (ht : ∀ M ∈ U, M.tr = -t) (hd : ∀ M ∈ U, M.det=t*k)
    (hp : ∀ M ∈ U, |M.a|≤(L:ℤ))
    (hne : ∀ M ∈ U, M.b≠0 ∧ M.c≠0) :
    U.card ≤ 2*D*(2*L+1) := by
  rw [←card_cube]
  apply card_le_mul_card_image_of_maps_to (f:=Mat.a) (fun M hM => mem_cube.mpr (hp M hM))
  intro p hpp
  apply le_trans _ (Nat.mul_le_mul_left 2 (hτ _ (factor_bound (k:=k) (mem_cube.mp hpp) hz)))
  exact label_at_pin (fun M h => ht M (mem_filter.mp h).1)
    (fun M h => hd M (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    (fun M h => hne M (mem_filter.mp h).1)

theorem fixed_delta_count {k t : ℤ} {U : Finset (Mat × Mat)} {L Z D R S : ℕ}
    (hk : k≠0) (ht : t≠0) (hz : |t|≤(Z:ℤ)) (hτ : tauBound (costArg L Z k) D)
    (ha : ∀ p ∈ U, p.1.det=k) (hb : ∀ p ∈ U, p.2.det=k)
    (hp : ∀ p ∈ U, |(label p).a|≤(L:ℤ))
    (hne : ∀ p ∈ U, (label p).b≠0 ∧ (label p).c≠0)
    (hr : ∀ p ∈ U, rows R S (delta p)) (hdet : ∀ p ∈ U, (delta p).det=t) :
    U.card ≤ 4*angleCost k t R S * (2*D*(2*L+1)) := by
  have hc : (U.image label).card≤2*D*(2*L+1) := by
    apply labels hτ hz
    · intro M hM
      obtain ⟨p,hh,rfl⟩ := mem_image.mp hM
      exact (tr_rel ((ha p hh).trans (hb p hh).symm)).trans (congrArg Neg.neg (hdet p hh))
    · intro M hM
      obtain ⟨p,hh,rfl⟩ := mem_image.mp hM
      exact (det_rel p.1 p.2).trans (congrArg₂ (·*·) (hdet p hh) (ha p hh))
    · intro M hM
      obtain ⟨p,hh,rfl⟩ := mem_image.mp hM
      exact hp p hh
    · intro M hM
      obtain ⟨p,hh,rfl⟩ := mem_image.mp hM
      exact hne p hh
  apply le_trans _ (Nat.mul_le_mul_left _ hc)
  apply card_le_mul_card_image_of_maps_to (f:=label) (fun p h => mem_image_of_mem _ h)
  intro M _
  exact fiber_bound hk ht (fun p hh => ha p (mem_filter.mp hh).1)
    (fun p hh => hr p (mem_filter.mp hh).1) (fun p hh => hdet p (mem_filter.mp hh).1)
    (fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)

end Mat
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.DeltaSum
section
open Finset
open scoped Classical
namespace ChenMoving.Box

theorem div_total_dyadic (A j : ℕ) : ∑ n ∈ range (2^j), A/(n+1) ≤ (j+1)*A := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < 2^j := by positivity
    rw [pow_succ,mul_two,sum_range_add]
    have hu : ∑ n ∈ range (2^j), A/(2^j+n+1) ≤ A := by
      calc
        _ ≤ ∑ _n ∈ range (2^j), A/(2^j) :=
          sum_le_sum (fun n _ => Nat.div_le_div_left (by omega) hp)
        _ ≤ _ := by rw [sum_const,card_range,smul_eq_mul,mul_comm];exact Nat.div_mul_le_self _ _
    exact (Nat.add_le_add ih hu).trans_eq (by ring)

theorem div_total (A Z : ℕ) : ∑ n ∈ range Z, A/(n+1) ≤ (Nat.log 2 Z+2)*A :=
  (sum_le_sum_of_subset (range_mono (Nat.lt_pow_succ_log_self (by decide : 1<2) Z).le)).trans
    (div_total_dyadic A (Nat.log 2 Z+1))

theorem card_by_abs {α : Type*} {U : Finset α} (f : α → ℤ) (F : ℕ → ℕ)
    (Z : ℕ) (hz : ∀ x ∈ U, f x ≠ 0 ∧ |f x| ≤ (Z:ℤ))
    (hh : ∀ t : ℤ, t ≠ 0 → |t| ≤ (Z:ℤ) → (U.filter (fun x => f x=t)).card ≤ F t.natAbs) :
    U.card ≤ 2*∑ i ∈ range Z, F (i+1) := by
  let s := (cube Z).erase 0
  have hs : Set.MapsTo f (↑U) (↑s) :=
    fun x hx => mem_erase.mpr ⟨(hz x hx).1,mem_cube.mpr (hz x hx).2⟩
  rw [card_eq_sum_card_fiberwise hs]
  apply le_trans (b:=∑ t ∈ s,F t.natAbs)
  · exact sum_le_sum fun t ht => hh t (mem_erase.mp ht).1 (mem_cube.mp (mem_erase.mp ht).2)
  have ht (t : ℤ) (h : t∈s) : t.natAbs-1∈range Z := by
    have h₁ := (mem_erase.mp h).1
    have h₂ := mem_cube.mp (mem_erase.mp h).2
    rw [cube_abs] at h₂
    rw [mem_range]
    omega
  rw [←sum_fiberwise_of_maps_to (g:=fun t => t.natAbs-1) ht, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi (t : ℤ) (h : t ∈ s.filter (fun t => t.natAbs-1=i)) : t.natAbs=i+1 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have := (mem_erase.mp h₁).1
    omega
  rw [sum_congr rfl (fun t h => congrArg F (hi t h)),sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  have hsub : s.filter (fun t => t.natAbs-1=i) ⊆ {((i+1:ℕ):ℤ),-((i+1:ℕ):ℤ)} := by
    intro t h
    simpa only [mem_insert,mem_singleton] using Int.natAbs_eq_iff.mp (hi t h)
  exact (card_le_card hsub).trans (by simpa using card_insert_le ((i+1:ℕ):ℤ) {-((i+1:ℕ):ℤ)})

namespace Mat

def nonsingularCost (k : ℤ) (L Z D R S : ℕ) :=
  2 * ((4*parallelCost k) * (2*((Nat.log 2 Z+2)*(k.natAbs*R*S)) + Z*3) * (2*D*(2*L+1)))

theorem nonsingular_count {k : ℤ} {U : Finset (Mat × Mat)} {L Z D R S : ℕ}
    (hk : k≠0) (hτ : tauBound (costArg L Z k) D)
    (ha : ∀ p ∈ U, p.1.det=k) (hb : ∀ p ∈ U, p.2.det=k)
    (hp : ∀ p ∈ U, |(label p).a|≤(L:ℤ))
    (hne : ∀ p ∈ U, (label p).b≠0 ∧ (label p).c≠0)
    (hr : ∀ p ∈ U, rows R S (delta p))
    (hdet : ∀ p ∈ U, (delta p).det≠0 ∧ |(delta p).det|≤(Z:ℤ)) :
    U.card ≤ nonsingularCost k L Z D R S := by
  let F := fun n : ℕ => (4*parallelCost k) * (2*(k.natAbs*R*S/n)+3) * (2*D*(2*L+1))
  apply (card_by_abs (fun p => (delta p).det) F Z hdet ?_).trans
  · unfold nonsingularCost
    dsimp only [F]
    rw [←sum_mul,←mul_sum,sum_add_distrib,←mul_sum,sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (div_total _ _)) _)))
  · intro t ht hz
    apply (fixed_delta_count hk ht hz hτ (fun p h => ha p (mem_filter.mp h).1)
      (fun p h => hb p (mem_filter.mp h).1) (fun p h => hp p (mem_filter.mp h).1)
      (fun p h => hne p (mem_filter.mp h).1) (fun p h => hr p (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)).trans_eq
    unfold angleCost F
    ring

end Mat
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingularStep
section
open Finset
namespace ChenMoving.Box

theorem remove_gcd {a b x : ℕ} (ha : 0<a) (h : a ∣ b*x) :
    a / a.gcd b ∣ x := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

theorem spacing {α : Type*} (U : Finset α) (z : α → ℤ) {R j : ℕ}
    (h₀ : j≠0) (hj : j≤R) (hz : ∀ p ∈ U, |z p|≤(R:ℤ))
    (hd : ∀ p ∈ U, ∀ q ∈ U, j ∣ (z p-z q).natAbs)
    (hi : Set.InjOn z (↑U)) :
    U.card ≤ 2*(3*R/j) := by
  classical
  rcases U.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  let f := fun p => z p-z q
  have hsub (p : α) (hp : p ∈ U) : (f p).natAbs/j ∈ Iic (2*R/j) := by
    have hh : |f p| ≤ (↑(2*R:ℕ):ℤ) := (abs_sub _ _).trans
      ((add_le_add (hz p hp) (hz q hq)).trans_eq (by push_cast;ring))
    rw [cube_abs] at hh
    exact mem_Iic.mpr (Nat.div_le_div_right (Int.ofNat_le.mp hh))
  have hr : U.card≤2*(Iic (2*R/j)).card := by
    apply card_le_mul_card_image_of_maps_to hsub
    intro i _
    let T := U.filter (fun p => (f p).natAbs/j=i)
    have hin : Set.InjOn f (↑T) := by
      intro p hp r hr he
      exact hi (mem_filter.mp hp).1 (mem_filter.mp hr).1 (sub_left_inj.mp he)
    have hsub' : T.image f ⊆ {((j*i:ℕ):ℤ), -((j*i:ℕ):ℤ)} := by
      intro m hm
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have h : (f p).natAbs = j*i := by
        rw [←he]
        exact (Nat.mul_div_cancel' (hd p hp q hq)).symm
      simpa only [mem_insert,mem_singleton] using Int.natAbs_eq_iff.mp h
    change T.card ≤ 2
    rw [←card_image_of_injOn hin]
    exact (card_le_card hsub').trans (by simpa using card_insert_le ((j*i:ℕ):ℤ) {-((j*i:ℕ):ℤ)})
  apply hr.trans
  rw [Nat.card_Iic]
  apply Nat.mul_le_mul_left
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h₀),add_mul,one_mul]
  have := Nat.div_mul_le_self (2*R) j
  omega

namespace Mat

def lin (C A : Mat) := C.d*A.a+C.a*A.d-C.b*A.c-C.c*A.b
def rowTag (C A : Mat) := C.b*A.a-C.a*A.b
def colTag (C A : Mat) := C.c*A.a-C.a*A.c
def offset (C A : Mat) := C.d*A.a-C.a*A.d

theorem lin_diff {A B : Mat} (he : A.det=B.det) (hz : (B.diff A).det=0) :
    (B.diff A).lin A=0 := by
  simp only [lin,diff,det] at *
  linear_combination -he - hz

theorem tag_eq {k : ℤ} {C A : Mat} (hc : C.det=0) (ha : A.det=k) (hl : C.lin A=0) :
    C.rowTag A * C.colTag A = -(C.a^2*k) := by
  simp only [rowTag,colTag,det,lin] at *
  linear_combination -A.a^2 * hc - C.a^2 * ha + (C.a*A.a) * hl

theorem offset_eq {C A : Mat} (hc : C.det=0) (hl : C.lin A=0) :
    C.c*C.rowTag A+C.b*C.colTag A = C.a*C.offset A := by
  simp only [rowTag,colTag,det,lin,offset] at *
  linear_combination -2*A.a * hc + C.a * hl

theorem offset_diff {k : ℤ} {C A B : Mat} (hk : k≠0) (hca : C.a≠0)
    (hc : C.det=0) (ha : A.det=k) (hb : B.det=k) (hl : C.lin A=0) (hm : C.lin B=0)
    (h : C.rowTag A=C.rowTag B) :
    C.colTag A=C.colTag B ∧ C.d*(A.a-B.a)=C.a*(A.d-B.d) := by
  have ht : C.rowTag A ≠ 0 := left_ne_zero_of_mul
    (by rw [tag_eq hc ha hl];exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hca) hk) :
      C.rowTag A*C.colTag A≠0)
  have hu : C.colTag A=C.colTag B := by
    apply mul_left_cancel₀ ht
    rw [tag_eq hc ha hl,h,tag_eq hc hb hm]
  have ho : C.offset A=C.offset B := by
    apply mul_left_cancel₀ hca
    rw [←offset_eq hc hl,←offset_eq hc hm,h,hu]
  unfold offset at ho
  exact ⟨hu,by linear_combination ho⟩

end Mat
end ChenMoving.Box
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingularFiber
section
open Finset
open scoped Classical

namespace ChenMoving.Box.Mat

def tag (p : Mat × Mat) := (delta p).rowTag p.1
def index (x y : ℤ) : ℕ := x.natAbs / x.natAbs.gcd y.natAbs

theorem index_factor {x : ℤ} (hx : x≠0) (y : ℤ) :
    x.natAbs.gcd y.natAbs * index x y=x.natAbs ∧ 0 < index x y ∧ index x y ≤ x.natAbs := by
  have hp := Int.natAbs_pos.mpr hx
  have he : x.natAbs.gcd y.natAbs * index x y=x.natAbs :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  refine ⟨he,?_,Nat.le_of_dvd hp (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))⟩
  exact Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at he;omega)

theorem tagged {U : Finset (Mat × Mat)} {k : ℤ} {R : ℕ} {C : Mat}
    (hk : k≠0) (hx : C.a≠0) (hc : C.det=0) (hR : |C.a|≤(R:ℤ))
    (ha : ∀ p ∈ U, p.1.det=k) (hb : ∀ p ∈ U, p.2.det=k)
    (hz : ∀ p ∈ U, |p.1.a|≤(R:ℤ)) (hd : ∀ p ∈ U,delta p=C)
    (ht : ∀ p ∈ U, ∀ q ∈ U, tag p=tag q) :
    U.card ≤ 2*(3*R/index C.a C.d) := by
  have hl (p : Mat × Mat) (hp : p ∈ U) : C.lin p.1=0 := by
    rw [←hd p hp]
    exact lin_diff ((ha p hp).trans (hb p hp).symm) ((congrArg det (hd p hp)).trans hc)
  have he (p : Mat × Mat) (hp : p ∈ U) (q : Mat × Mat) (hq : q ∈ U) :
      C.rowTag p.1=C.rowTag q.1 := by
    have := ht p hp q hq
    simpa only [tag,hd p hp,hd q hq] using this
  have he' (p : Mat × Mat) (hp : p ∈ U) (q : Mat × Mat) (hq : q ∈ U) :=
    offset_diff hk hx hc (ha p hp) (ha q hq) (hl p hp) (hl q hq) (he p hp q hq)
  have hi := (index_factor hx C.d).2
  rw [cube_abs] at hR
  apply spacing U (fun p => p.1.a) hi.1.ne' (hi.2.trans (Int.ofNat_le.mp hR)) hz
  · intro p hp q hq
    have hs : C.a ∣ C.d*(p.1.a-q.1.a) := ⟨_,(he' p hp q hq).2⟩
    apply remove_gcd (Int.natAbs_pos.mpr hx)
    rw [←Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.mpr hs
  · intro p hp q hq h
    change p.1.a=q.1.a at h
    obtain ⟨hcol,hoff⟩ := he' p hp q hq
    have hrow := he p hp q hq
    rw [rowTag,rowTag,h] at hrow
    rw [colTag,colTag,h] at hcol
    rw [h,sub_self,mul_zero] at hoff
    have hh : p.1=q.1 := Mat.ext h
      (mul_left_cancel₀ hx (sub_right_inj.mp hrow)) (mul_left_cancel₀ hx (sub_right_inj.mp hcol))
      (sub_eq_zero.mp ((mul_eq_zero.mp hoff.symm).resolve_left hx))
    have hdiff := (hd p hp).trans (hd q hq).symm
    unfold delta at hdiff
    rw [hh] at hdiff
    exact Prod.ext hh (diff_inj hdiff)

theorem singular_fixed {U : Finset (Mat × Mat)} {k : ℤ} {R : ℕ} {C : Mat}
    (hk : k≠0) (hx : C.a≠0) (hc : C.det=0) (hR : |C.a|≤(R:ℤ))
    (ha : ∀ p ∈ U, p.1.det=k) (hb : ∀ p ∈ U, p.2.det=k)
    (hz : ∀ p ∈ U, |p.1.a|≤(R:ℤ)) (hd : ∀ p ∈ U,delta p=C) :
    U.card ≤ 2*(3*R/index C.a C.d)*(2*(-(C.a^2*k)).natAbs.divisors.card) := by
  have htags : (U.image tag).card ≤ 2*(-(C.a^2*k)).natAbs.divisors.card := by
    apply int_divisor_count (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hx) hk))
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hl := lin_diff ((ha p hp).trans (hb p hp).symm)
      (show (p.2.diff p.1).det=0 from (congrArg det (hd p hp)).trans hc)
    change (delta p).lin p.1=0 at hl
    rw [hd p hp] at hl
    rw [tag,hd p hp]
    exact ⟨_,(tag_eq hc (ha p hp) hl).symm⟩
  apply le_trans _ (Nat.mul_le_mul_left _ htags)
  apply card_le_mul_card_image_of_maps_to (f:=tag) (fun p h => mem_image_of_mem _ h)
  intro i _
  exact tagged hk hx hc hR (fun p h => ha p (mem_filter.mp h).1)
    (fun p h => hb p (mem_filter.mp h).1) (fun p h => hz p (mem_filter.mp h).1)
    (fun p h => hd p (mem_filter.mp h).1) (fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)

def singularArg (k : ℤ) (r s : ℕ) := r*s+r^2*k.natAbs

theorem singular_diagonal {U : Finset (Mat × Mat)} {k x y : ℤ} {R r s D : ℕ}
    (hk : k≠0) (hx : x≠0) (hy : y≠0) (hR : r≤R)
    (hr : |x|≤(r:ℤ)) (hs : |y|≤(s:ℤ)) (hτ : tauBound (singularArg k r s) D)
    (ha : ∀ p ∈ U, p.1.det=k) (hb : ∀ p ∈ U, p.2.det=k)
    (hz : ∀ p ∈ U, |p.1.a|≤(R:ℤ)) (hd : ∀ p ∈ U,(delta p).det=0)
    (hu : ∀ p ∈ U, (delta p).a=x ∧ (delta p).d=y) :
    U.card ≤ 2*(3*R/index x y)*(2*D)*(2*D) := by
  have hxr : x.natAbs≤r := Int.ofNat_le.mp (by rwa [←cube_abs])
  have hys : y.natAbs ≤ s := Int.ofNat_le.mp (by rwa [←cube_abs])
  have ht₁ : (x*y).natAbs.divisors.card ≤ D :=
    hτ _ (by rw [Int.natAbs_mul];exact (Nat.mul_le_mul hxr hys).trans (Nat.le_add_right ..))
  have ht₂ : (-(x^2*k)).natAbs.divisors.card ≤ D := by
    apply hτ
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxr 2)).trans (Nat.le_add_left ..)
  have hp (p : Mat × Mat) (h : p ∈ U) : (delta p).b*(delta p).c=x*y := by
    obtain ⟨h₁,h₂⟩ := hu p h
    have := hd p h
    rw [det,h₁,h₂] at this;omega
  let f := fun p => (delta p).b
  have hW : (U.image f).card≤2*D := by
    apply le_trans _ (Nat.mul_le_mul_left _ ht₁)
    apply int_divisor_count (mul_ne_zero hx hy)
    intro m hm
    obtain ⟨p,h,rfl⟩ := mem_image.mp hm
    exact ⟨_,(hp p h).symm⟩
  apply le_trans _ (Nat.mul_le_mul_left _ hW)
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun p h => mem_image_of_mem _ h)
  intro m hm
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hm
  obtain ⟨h₁,h₂⟩ := hu p hp'
  have hfix (q : Mat × Mat) (h : q∈U.filter (fun q => f q=f p)) : delta q=delta p := by
    obtain ⟨hq,he⟩ := mem_filter.mp h
    change (delta q).b=(delta p).b at he
    refine Mat.ext ((hu q hq).1.trans h₁.symm) he ?_ ((hu q hq).2.trans h₂.symm)
    apply mul_left_cancel₀ (left_ne_zero_of_mul (show (delta q).b*(delta q).c≠0 by
      rw [hp q hq];exact mul_ne_zero hx hy))
    rw [hp q hq,he,hp p hp']
  have hN : (delta p).a ≠ 0 := by rwa [h₁]
  have hG : |(delta p).a|≤(R:ℤ) := by rw [h₁];exact hr.trans (Int.ofNat_le.mpr hR)
  apply (singular_fixed hk hN (hd p hp') hG (fun q h => ha q (mem_filter.mp h).1)
    (fun q h => hb q (mem_filter.mp h).1) (fun q h => hz q (mem_filter.mp h).1) hfix).trans
  rw [h₁,h₂]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht₂)

end ChenMoving.Box.Mat
end
