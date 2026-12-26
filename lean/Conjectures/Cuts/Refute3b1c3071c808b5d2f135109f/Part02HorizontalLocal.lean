import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base

/- HorizontalLocal -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Horizontal

abbrev Plane := Fin 3 → ℝ

/-- The maximum minus the reflected maximum at diagonal offset one. -/
def value (α β r s t : ℝ) :=
  max (max (1 + |s|) (-1 + |t|)) (r + α*s + β*t) -
  max (max (-1 + |s|) (1 + |t|)) (-r - α*s - β*t)

def axis : Plane := ![0, 1, -1]
def point (s d : ℝ) : Plane := ![1, s, d-s]
def coord (i : Fin 3) : Form Plane := LinearMap.proj i

abbrev Fits (α β r k ℓ : ℝ) (E : Plane → ℝ) : Prop :=
  ∀ s t : ℝ, value α β r s t = ℓ + psi (E ![1,s,t]) k

private lemma along (x v : Plane) :
    Tendsto (fun c : ℝ => x + c • v) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := v)))

private theorem near_lt (p q : Form Plane) (x : Plane) (h : p x < q x) :
    ∀ᶠ y in 𝓝 x, p y < q y :=
  p.continuous_of_finiteDimensional.continuousAt.eventually_lt
    q.continuous_of_finiteDimensional.continuousAt h

variable {α β r k ℓ : ℝ} {E : Plane → ℝ}

/-- A nonzero tangential slope in a locally linear piece forces strict clipping
inequalities. Their strictness persists under small changes of both coordinates. -/
private theorem expose {x : Plane} {P : Form Plane} (hx : x 0 = 1)
    (hp : 0 < P axis) (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E)
    (hv : ∀ᶠ y in 𝓝 x, y 0 = 1 → value α β r (y 1) (y 2) = P y) :
    ∃ Q : Form Plane, ∀ᶠ y in 𝓝 x, E y = Q y := by
  have hclip : ∀ᶠ y in 𝓝 x, y 0 = 1 → P y - ℓ = psi (E y) k := by
    filter_upwards [hv] with y hy hy₀
    have he : ![1,y 1,y 2] = y := by
      funext i
      fin_cases i
      · exact hy₀.symm
      · rfl
      · rfl
    rw [← hy hy₀, h, he, add_sub_cancel_left]
  have ht : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := eventually_mem_nhdsWithin
  obtain ⟨c, hc, h₁, h₂⟩ :=
    (ht.and (((along x axis).eventually hclip).and ((along x (-axis)).eventually hclip))).exists
  have up := psi_le (E (x + c • axis)) k
  have lo := neg_le_psi (E (x + c • -axis)) k
  rw [← h₁ (by simp [hx,axis]), map_add, map_smul, smul_eq_mul, abs_of_pos hk] at up
  rw [← h₂ (by simp [hx,axis]), map_add, map_smul, map_neg, smul_eq_mul, abs_of_pos hk] at lo
  have hs : |P x - ℓ| < k := by
    rw [abs_lt]
    constructor <;> linarith only [up,lo,mul_pos hc hp]
  have hs' : ∀ᶠ y in 𝓝 x, |P y - ℓ| < k :=
    (P.continuous_of_finiteDimensional.sub continuous_const).abs.continuousAt.eventually
      (eventually_lt_nhds hs)
  have hnorm : Tendsto (fun y : Plane => (y 0)⁻¹ • y) (𝓝 x) (𝓝 x) := by
    have hx' : x 0 ≠ 0 := by rw [hx]; norm_num
    have hi : Tendsto (fun y : Plane => (y 0)⁻¹) (𝓝 x) (𝓝 ((x 0)⁻¹)) :=
      (continuous_apply 0).continuousAt.inv₀ hx'
    have hy : Tendsto (fun y : Plane => y) (𝓝 x) (𝓝 x) := tendsto_id
    simpa only [hx, inv_one, one_smul] using hi.smul hy
  have hpos : ∀ᶠ y in 𝓝 x, 0 < y 0 :=
    (continuous_apply 0).continuousAt.eventually (eventually_gt_nhds (show 0 < x 0 by rw [hx]; norm_num))
  refine ⟨P - ℓ • coord 0, ?_⟩
  filter_upwards [hpos, hnorm.eventually (hclip.and hs')] with y hy hh
  have he := hh.1 (by simp [hy.ne'])
  have hei := psi_inner (E := E ((y 0)⁻¹ • y)) (b := k) (by rw [← he]; exact hh.2)
  rw [hei, hE.hom (inv_nonneg.mpr hy.le), map_smul, smul_eq_mul] at he
  change E y = P y - ℓ * y 0
  field_simp at he
  linarith only [he]

private def A : Form Plane := coord 0 + coord 1
private def B : Form Plane := coord 0 + coord 2
private def H (α β r : ℝ) : Form Plane := r • coord 0 + α • coord 1 + β • coord 2

private theorem center_formula (x : Plane)
    (h₁ : 0 < x 1) (h₂ : 0 < x 2)
    (h₃ : -x 0 + x 2 < x 0 + x 1) (h₄ : -x 0 + x 1 < x 0 + x 2) :
    ∀ᶠ y in 𝓝 x, y 0 = 1 → value α β r (y 1) (y 2) =
      max (A y) (H α β r y) - max (B y) (-H α β r y) := by
  filter_upwards [near_lt 0 (coord 1) x h₁, near_lt 0 (coord 2) x h₂,
    near_lt (-coord 0 + coord 2) A x h₃, near_lt (-coord 0 + coord 1) B x h₄]
    with y h₁' h₂' h₃' h₄' hy
  change 0 < y 1 at h₁'
  change 0 < y 2 at h₂'
  change -y 0 + y 2 < y 0 + y 1 at h₃'
  change -y 0 + y 1 < y 0 + y 2 at h₄'
  rw [hy] at h₃' h₄'
  rw [value, abs_of_pos h₁', abs_of_pos h₂', max_eq_left h₃'.le, max_eq_right h₄'.le]
  have hm : H α β r y = r + α * y 1 + β * y 2 := by
    change r * y 0 + α * y 1 + β * y 2 = _
    rw [hy,mul_one]
  rw [hm, show -r - α * y 1 - β * y 2 = -(r + α * y 1 + β * y 2) by ring]
  change _ = max (y 0 + y 1) _ - max (y 0 + y 2) _
  rw [hy]

private theorem center_affine (x : Plane) (ha : -1 < α-β) (hx : x 0 = 1)
    (h₁ : 0 < x 1) (h₂ : 0 < x 2)
    (h₃ : -x 0 + x 2 < x 0 + x 1) (h₄ : -x 0 + x 1 < x 0 + x 2)
    (hna : H α β r x ≠ A x) (hnb : -H α β r x ≠ B x) :
    ∃ P : Form Plane, 0 < P axis ∧
      ∀ᶠ y in 𝓝 x, y 0 = 1 → value α β r (y 1) (y 2) = P y := by
  have hm := center_formula (α := α) (β := β) (r := r) x h₁ h₂ h₃ h₄
  have av : A axis = 1 := by norm_num [A, coord, axis]
  have bv : B axis = -1 := by norm_num [B, coord, axis]
  have cv : H α β r axis = α - β := by simp [H, coord, axis, sub_eq_add_neg]
  rcases lt_or_gt_of_ne hna with low | high
  · rcases lt_or_gt_of_ne hnb with lo | hi
    · refine ⟨A - B, by rw [LinearMap.sub_apply,av,bv]; norm_num, ?_⟩
      filter_upwards [hm,near_lt (H α β r) A x low,near_lt (-H α β r) B x lo]
        with y hy hu hv h0
      rw [LinearMap.neg_apply] at hv
      rw [hy h0, max_eq_left hu.le, max_eq_left hv.le, LinearMap.sub_apply]
    · refine ⟨A + H α β r, by rw [LinearMap.add_apply,av,cv]; linarith, ?_⟩
      filter_upwards [hm,near_lt (H α β r) A x low,near_lt B (-H α β r) x hi]
        with y hy hu hv h0
      rw [LinearMap.neg_apply] at hv
      rw [hy h0, max_eq_left hu.le, max_eq_right hv.le, LinearMap.add_apply]
      change A y - -H α β r y = _
      ring
  have hab : 0 < A x + B x := by
    change 0 < (x 0 + x 1) + (x 0 + x 2)
    linarith
  have lo : -H α β r x < B x := by linarith only [hab, high]
  refine ⟨H α β r - B, by rw [LinearMap.sub_apply,bv,cv]; linarith, ?_⟩
  filter_upwards [hm, near_lt A (H α β r) x high, near_lt (-H α β r) B x lo]
    with y hy hu hv h0
  rw [LinearMap.neg_apply] at hv
  rw [hy h0, max_eq_right hu.le, max_eq_left hv.le, LinearMap.sub_apply]

private theorem avoid_eq (p q : Form Plane) (x : Plane) (hv : p axis ≠ q axis) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, p (x + c • axis) ≠ q (x + c • axis) := by
  by_cases h : p x = q x
  · filter_upwards [eventually_mem_nhdsWithin] with c hc
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h]
    exact fun he => hv (mul_left_cancel₀ (show 0 < c from hc).ne' (add_left_cancel he))
  rcases lt_or_gt_of_ne h with hu | hu
  · exact ((along x axis).eventually (near_lt p q x hu)).mono fun _ ht => ht.ne
  · exact ((along x axis).eventually (near_lt q p x hu)).mono fun _ ht => ht.ne'

/-- Each line of positive fixed coordinate sum has a point where the preactivation
is locally linear. Hence it cannot carry an intrinsic ridge. -/
theorem positive_witness (ha : -1 < α-β) (hb : α-β < 1) (hk : 0 < k)
    (hE : Shallow E) (h : Fits α β r k ℓ E) (l : Form Plane) (hl : l axis = 0)
    (d : ℝ) (hd : 0 < d) (hz : l ![1,d,d] = 0) :
    ∃ x : Plane, l x = 0 ∧ ∃ Q : Form Plane, ∀ᶠ y in 𝓝 x, E y = Q y := by
  let z : Plane := ![1,d,d]
  have hv : H α β r axis = α - β := by simp [H, coord, axis, sub_eq_add_neg]
  have hA : H α β r axis ≠ A axis := by rw [hv]; norm_num [A, coord, axis]; linarith
  have hB : (-H α β r) axis ≠ B axis := by
    rw [LinearMap.neg_apply,hv]
    norm_num [B, coord, axis]
    linarith
  have h₁ : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := eventually_mem_nhdsWithin
  have h₂ : ∀ᶠ c : ℝ in 𝓝[>] 0, c < d :=
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ c : ℝ in 𝓝[>] 0, c < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc₁, hc₂, hc₃, hcA, hcB⟩ :=
    (h₁.and (h₂.and (h₃.and ((avoid_eq _ _ z hA).and (avoid_eq _ _ z hB))))).exists
  let x := z + c • axis
  have hx : x 0 = 1 := by simp [x,z,axis]
  have hs : x 1 = d + c := by simp [x,z,axis]
  have ht : x 2 = d - c := by simp [x,z,axis,sub_eq_add_neg]
  obtain ⟨P,hp,hm⟩ := center_affine (r := r) x ha hx (by linarith) (by linarith)
    (by linarith) (by linarith) hcA hcB
  refine ⟨x, ?_, expose hx hp hk hE h hm⟩
  change l (z + c • axis) = 0
  rw [map_add, map_smul, hl, smul_zero, add_zero]
  exact hz

end MaxFive.Horizontal
end
end

/- Ridges -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive.Shallow

section Algebra
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {f g : E → ℝ} {S T : Finset (Form E)}

private theorem normal_vector (l : Form E) (hl : l ≠ 0) : ∃ v : E, l v = 1 := by
  have hv : ∃ v : E, l v ≠ 0 := by
    by_contra! he
    exact hl (LinearMap.ext he)
  obtain ⟨v, hv⟩ := hv
  exact ⟨(l v)⁻¹ • v, by simp [hv]⟩

theorem smul_of_ker_le {l m : Form E} (hl : l ≠ 0)
    (h : LinearMap.ker l ≤ LinearMap.ker m) : ∃ r : ℝ, m = r • l := by
  obtain ⟨v, hv⟩ := normal_vector l hl
  refine ⟨m v, LinearMap.ext fun x => ?_⟩
  have hz : x - l x • v ∈ LinearMap.ker l := by simp [hv]
  have hm : m (x - l x • v) = 0 := h hz
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hm
  rw [hm, LinearMap.smul_apply, smul_eq_mul, mul_comm]

theorem exists_ker_witness {l m : Form E} (hl : l ≠ 0) (hm : m ≠ 0)
    (hne : LinearMap.ker l ≠ LinearMap.ker m) : ∃ v : E, l v = 0 ∧ m v ≠ 0 := by
  by_contra! he
  obtain ⟨r, hr⟩ := smul_of_ker_le (m := m) hl (fun x hx => he x hx)
  have hr0 : r ≠ 0 := by
    intro h
    exact hm (by simp [hr, h])
  apply hne
  ext x
  simp [hr, hr0]

private def OnFaces (S : Finset (Form E)) (f : E → ℝ) : Prop :=
  ∃ (p : Form E) (a : Form E → ℝ), ∀ x, f x = p x + ∑ L ∈ S, a L * |L x|

private theorem OnFaces.linear (S : Finset (Form E)) (l : Form E) :
    OnFaces S (fun x => l x) := ⟨l, fun _ => 0, by simp⟩

private theorem OnFaces.absolute {l : Form E} (hl : l ∈ S) :
    OnFaces S (fun x => |l x|) := by
  classical
  exact ⟨0, fun m => if m = l then 1 else 0, by simp [ite_mul, hl]⟩

private theorem OnFaces.add (hf : OnFaces S f) (hg : OnFaces S g) :
    OnFaces S (fun x => f x + g x) := by
  obtain ⟨p, a, hp⟩ := hf
  obtain ⟨q, b, hq⟩ := hg
  refine ⟨p + q, fun L => a L + b L, fun x => ?_⟩
  simp only [hp, hq, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem OnFaces.mul (r : ℝ) (hf : OnFaces S f) :
    OnFaces S (fun x => r * f x) := by
  obtain ⟨p, a, hp⟩ := hf
  refine ⟨r • p, fun L => r * a L, fun x => ?_⟩
  simp only [hp, LinearMap.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

private theorem OnFaces.sum {ι : Type} (I : Finset ι) (F : ι → E → ℝ)
    (h : ∀ i ∈ I, OnFaces S (F i)) : OnFaces S (fun x => ∑ i ∈ I, F i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (OnFaces.linear S 0)
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Reindex each contributing face by a form with the same kernel. -/
private theorem onFaces_transfer {p : Form E} {a : Form E → ℝ}
    (hf : ∀ x, f x = p x + ∑ L ∈ S, a L * |L x|)
    (h : ∀ l ∈ S, l ≠ 0 → a l ≠ 0 → ∃ m ∈ T, LinearMap.ker l = LinearMap.ker m) :
    OnFaces T f := by
  rw [show f = (fun x => p x + ∑ L ∈ S, a L * |L x|) from funext hf]
  refine (OnFaces.linear T p).add (OnFaces.sum S (fun l x => a l * |l x|) ?_)
  intro l hl
  by_cases h0 : l = 0
  · simpa [h0] using (OnFaces.linear T 0)
  by_cases ha : a l = 0
  · simpa [ha] using (OnFaces.linear T 0)
  obtain ⟨m, hm, he⟩ := h l hl h0 ha
  have hm0 : m ≠ 0 := by
    intro heq
    obtain ⟨v, hv⟩ := normal_vector l h0
    have hv' : v ∈ LinearMap.ker l := by rw [he, heq]; simp
    simp [hv] at hv'
  obtain ⟨r, hr⟩ := smul_of_ker_le hm0 he.ge
  have hh := ((OnFaces.absolute hm).mul |r|).mul (a l)
  simpa only [hr, LinearMap.smul_apply, smul_eq_mul, abs_mul] using hh

private theorem OnFaces.mono (hf : OnFaces S f) (hst : S ⊆ T) : OnFaces T f := by
  obtain ⟨p, a, hp⟩ := hf
  exact onFaces_transfer hp fun l hl _ _ => ⟨l, hst hl, rfl⟩

private theorem exists_onFaces (hf : Shallow f) : ∃ S, OnFaces S f := by
  classical
  induction hf with
  | lin l => exact ⟨∅, OnFaces.linear _ l⟩
  | ridge l => exact ⟨{l}, OnFaces.absolute (by simp)⟩
  | add _ _ ih ig =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨T, hT⟩ := ig
    exact ⟨S ∪ T, (hS.mono subset_union_left).add (hT.mono subset_union_right)⟩
  | mul r _ ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨S, hS.mul r⟩

private theorem minimal_ridges (hf : Shallow f) :
    ∃ (S : Finset (Form E)) (p : Form E) (a : Form E → ℝ),
      (∀ x, f x = p x + ∑ L ∈ S, a L * |L x|) ∧
      (∀ l ∈ S, l ≠ 0) ∧ (∀ l ∈ S, a l ≠ 0) ∧
      (∀ l ∈ S, ∀ m ∈ S, l ≠ m → LinearMap.ker l ≠ LinearMap.ker m) := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Finset (Form E), S.card = n ∧ OnFaces S f := by
    obtain ⟨S, hS⟩ := exists_onFaces hf
    exact ⟨S.card, S, rfl, hS⟩
  obtain ⟨S, hcard, p, a, hp⟩ := Nat.find_spec hex
  have hmin : ∀ l ∈ S, (l ≠ 0 ∧ a l ≠ 0) ∧
      ∀ m ∈ S, l ≠ m → LinearMap.ker l ≠ LinearMap.ker m := by
    intro l hl
    by_contra hbad
    have herase : OnFaces (S.erase l) f := by
      refine onFaces_transfer hp ?_
      intro u hu hu0 hau
      by_cases he : u = l
      · subst u
        by_contra! hnone
        exact hbad ⟨⟨hu0, hau⟩, fun m hm hne => hnone m (mem_erase.mpr ⟨hne.symm, hm⟩)⟩
      · exact ⟨u, mem_erase.mpr ⟨he, hu⟩, rfl⟩
    have hle := Nat.find_min' hex ⟨S.erase l, rfl, herase⟩
    rw [← hcard] at hle
    exact (Finset.card_erase_lt_of_mem hl).not_ge hle
  exact ⟨S, p, a, hp, fun l hl => (hmin l hl).1.1, fun l hl => (hmin l hl).1.2,
    fun l hl => (hmin l hl).2⟩

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem along_ray (x v : E) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa [ContinuousWithinAt] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)

/-- A relatively open piece of one hyperplane avoids finitely many other hyperplanes
at some point, retaining any given ambient neighborhood property. -/
theorem avoid_ridges (S : Finset (Form E)) (l : Form E) (hl : l ≠ 0)
    (hs : ∀ m ∈ S, m ≠ 0 ∧ LinearMap.ker l ≠ LinearMap.ker m)
    {z : E} (hz : l z = 0) {P : E → Prop} (hp : ∀ᶠ y in 𝓝 z, P y) :
    ∃ x, l x = 0 ∧ (∀ᶠ y in 𝓝 x, P y) ∧ ∀ m ∈ S, m x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨z, hz, hp, by simp⟩
  | @insert m S hm ih =>
    obtain ⟨x, hx, hpx, hsx⟩ := ih fun n hn => hs n (mem_insert_of_mem hn)
    by_cases hmx : m x = 0
    · obtain ⟨hm0, hk⟩ := hs m (mem_insert_self _ _)
      obtain ⟨v, hv, hmv⟩ := exists_ker_witness hl hm0 hk
      have ha : ∀ᶠ y in 𝓝 x, ∀ n ∈ S, n y ≠ 0 :=
        (eventually_all_finset S).mpr fun n hn =>
          n.continuous_of_finiteDimensional.continuousAt.eventually
            (eventually_ne_nhds (hsx n hn))
      have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hpt, hst⟩ :=
        (ht0.and ((along_ray x v).eventually (hpx.eventually_nhds.and ha))).exists
      refine ⟨x + t • v, by simp [hx, hv], hpt, ?_⟩
      intro n hn
      rcases mem_insert.mp hn with rfl | hn
      · simp [hmx, ht.ne', hmv]
      · exact hst n hn
    · exact ⟨x, hx, hpx, by simpa [hmx] using hsx⟩

/-- Off all listed faces the absolute part agrees locally with a single linear form. -/
theorem local_ridge_sum (S : Finset (Form E)) (a : Form E → ℝ)
    {x : E} (hx : ∀ l ∈ S, l x ≠ 0) :
    ∃ p : Form E, ∀ᶠ y in 𝓝 x, (∑ l ∈ S, a l * |l y|) = p y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert l S hl ih =>
    obtain ⟨p, hp⟩ := ih fun m hm => hx m (mem_insert_of_mem hm)
    have hc := l.continuous_of_finiteDimensional.continuousAt (x := x)
    rcases lt_or_gt_of_ne (hx l (mem_insert_self _ _)) with hn | hn
    · refine ⟨(-a l) • l + p, ?_⟩
      filter_upwards [hp, hc.eventually (eventually_lt_nhds hn)] with y hy hly
      simp [Finset.sum_insert hl, abs_of_neg hly, hy]
    · refine ⟨a l • l + p, ?_⟩
      filter_upwards [hp, hc.eventually (eventually_gt_nhds hn)] with y hy hly
      simp [Finset.sum_insert hl, abs_of_pos hly, hy]

omit [FiniteDimensional ℝ E] in
/-- The central second difference along a normal rules out a nonzero affine ridge. -/
private theorem coeff_zero_of_local_affine {l : Form E} (hl : l ≠ 0)
    {x : E} (hx : l x = 0) {a : ℝ} {p : Form E} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, a * |l y| = p y + c) : a = 0 := by
  obtain ⟨v, hv⟩ := normal_vector l hl
  have hzero := h.self_of_nhds
  rw [hx, abs_zero, mul_zero] at hzero
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h₁, h₂⟩ :=
    (ht0.and (((along_ray x v).eventually h).and ((along_ray x (-v)).eventually h))).exists
  simp [hx, hv, abs_of_pos ht] at h₁ h₂
  have hat : a * t = 0 := by linarith
  exact (mul_eq_zero.mp hat).resolve_right ht.ne'

/-- A minimal representation has pairwise different hyperplanes. At every point
of each of these hyperplanes the function fails to be locally affine. -/
theorem intrinsic_ridges (hf : Shallow f) :
    ∃ (S : Finset (Form E)) (p : Form E) (a : Form E → ℝ),
      (∀ x, f x = p x + ∑ L ∈ S, a L * |L x|) ∧
      (∀ l ∈ S, l ≠ 0) ∧ (∀ l ∈ S, a l ≠ 0) ∧
      (∀ l ∈ S, ∀ m ∈ S, l ≠ m → LinearMap.ker l ≠ LinearMap.ker m) ∧
      ∀ l ∈ S, ∀ z : E, l z = 0 → ∀ (p : Form E) (c : ℝ),
        ¬ (∀ᶠ y in 𝓝 z, f y = p y + c) := by
  classical
  obtain ⟨S, p, a, hp, hS, ha, hd⟩ := minimal_ridges hf
  refine ⟨S, p, a, hp, hS, ha, hd, ?_⟩
  intro l hl z hz q c hq
  have hs : ∀ m ∈ S.erase l, m ≠ 0 ∧ LinearMap.ker l ≠ LinearMap.ker m := by
    intro m hm
    obtain ⟨hne, hm⟩ := mem_erase.mp hm
    exact ⟨hS m hm, hd l hl m hm hne.symm⟩
  obtain ⟨x, hx, hqx, hsx⟩ := avoid_ridges _ l (hS l hl) hs hz hq
  obtain ⟨r, hr⟩ := local_ridge_sum _ a hsx
  apply ha l hl
  refine coeff_zero_of_local_affine (hS l hl) hx (p := q - p - r) (c := c) ?_
  filter_upwards [hqx, hr] with y hqy hry
  rw [hp y, ← Finset.add_sum_erase S _ hl, hry] at hqy
  simp only [LinearMap.sub_apply]
  linarith

/-- Every hyperplane not among the prescribed ones admits a locally affine point. -/
theorem ridges_affine (hf : Shallow f) (T : Finset (Form E))
    (h : ∀ l : Form E, l ≠ 0 → (∀ L ∈ T, LinearMap.ker l ≠ LinearMap.ker L) →
      ∃ z : E, l z = 0 ∧ ∃ (p : Form E) (c : ℝ), ∀ᶠ y in 𝓝 z, f y = p y + c) :
    ∃ (p : Form E) (a : Form E → ℝ), ∀ x, f x = p x + ∑ L ∈ T, a L * |L x| := by
  obtain ⟨S, p, a, hp, hS, _, _, hsing⟩ := hf.intrinsic_ridges
  refine onFaces_transfer hp ?_
  intro l hl hl0 _
  by_contra! hnone
  obtain ⟨z, hz, q, c, hq⟩ := h l hl0 hnone
  exact hsing l hl z hz q c hq

theorem ridges (hf : Shallow f) (T : Finset (Form E))
    (h : ∀ l : Form E, l ≠ 0 → (∀ L ∈ T, LinearMap.ker l ≠ LinearMap.ker L) →
      ∃ z : E, l z = 0 ∧ ∃ p : Form E, ∀ᶠ y in 𝓝 z, f y = p y) :
    ∃ (p : Form E) (a : Form E → ℝ), ∀ x, f x = p x + ∑ L ∈ T, a L * |L x| := by
  apply hf.ridges_affine T
  intro l hl hT
  obtain ⟨z, hz, p, hp⟩ := h l hl hT
  exact ⟨z, hz, p, 0, by simpa using hp⟩

/-- In the even case the linear part of any such representation vanishes. -/
theorem ridges_even (hf : Shallow f) (T : Finset (Form E))
    (he : ∀ x, f (-x) = f x)
    (h : ∀ l : Form E, l ≠ 0 → (∀ L ∈ T, LinearMap.ker l ≠ LinearMap.ker L) →
      ∃ z : E, l z = 0 ∧ ∃ p : Form E, ∀ᶠ y in 𝓝 z, f y = p y) :
    ∃ a : Form E → ℝ, ∀ x, f x = ∑ L ∈ T, a L * |L x| := by
  obtain ⟨p, a, hp⟩ := hf.ridges T h
  refine ⟨a, fun x => ?_⟩
  have hneg := hp (-x)
  simp only [he x, map_neg, abs_neg] at hneg
  linarith [hp x]

theorem linear_of_local (hf : Shallow f)
    (h : ∀ l : Form E, l ≠ 0 →
      ∃ z : E, l z = 0 ∧ ∃ p : Form E, ∀ᶠ y in 𝓝 z, f y = p y) :
    ∃ p : Form E, ∀ x, f x = p x := by
  obtain ⟨p, a, hp⟩ := hf.ridges ∅ (fun l hl _ => h l hl)
  exact ⟨p, by simpa using hp⟩

/-- The zero set contains an open set meeting every central hyperplane.
The case of no nonzero forms requires no assumption that the open set is nonempty. -/
theorem zero_of_open (hf : Shallow f) {U : Set E} (ho : IsOpen U)
    (hz : ∀ z ∈ U, f z = 0) (hmeet : ∀ l : Form E, l ≠ 0 → ∃ z ∈ U, l z = 0) :
    ∀ x, f x = 0 := by
  have hlocal : ∀ l : Form E, l ≠ 0 →
      ∃ z : E, l z = 0 ∧ ∃ p : Form E, ∀ᶠ y in 𝓝 z, f y = p y := by
    intro l hl
    obtain ⟨z, hu, hzl⟩ := hmeet l hl
    exact ⟨z, hzl, 0, (ho.eventually_mem hu).mono hz⟩
  obtain ⟨p, hp⟩ := hf.linear_of_local hlocal
  by_cases h0 : p = 0
  · simp [hp, h0]
  obtain ⟨z, hu, hzp⟩ := hmeet p h0
  obtain ⟨v, hv⟩ := normal_vector p h0
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htU⟩ := (ht0.and ((along_ray z v).eventually (ho.eventually_mem hu))).exists
  have he := hz _ htU
  simp [hp, hzp, hv, ht.ne'] at he

/-- An open zero set missing at most one central hyperplane forces an even
shallow function to be a single absolute-linear term. -/
theorem single_ridge_of_open_even (hf : Shallow f) {U : Set E} (q : Form E)
    (he : ∀ x, f (-x) = f x) (ho : IsOpen U) (hz : ∀ z ∈ U, f z = 0)
    (hmeet : ∀ l : Form E, l ≠ 0 → LinearMap.ker l ≠ LinearMap.ker q →
      ∃ z ∈ U, l z = 0) :
    ∃ a : ℝ, ∀ x, f x = a * |q x| := by
  have hlocal : ∀ l : Form E, l ≠ 0 →
      (∀ L ∈ ({q} : Finset (Form E)), LinearMap.ker l ≠ LinearMap.ker L) →
      ∃ z : E, l z = 0 ∧ ∃ p : Form E, ∀ᶠ y in 𝓝 z, f y = p y := by
    intro l hl hT
    obtain ⟨z, hu, hzl⟩ := hmeet l hl (hT q (mem_singleton_self q))
    exact ⟨z, hzl, 0, (ho.eventually_mem hu).mono hz⟩
  obtain ⟨a, ha⟩ := hf.ridges_even {q} he hlocal
  exact ⟨a q, by simpa using ha⟩

theorem zero_of_open_even (hf : Shallow f) {U : Set E} (q : Form E)
    (he : ∀ x, f (-x) = f x) (ho : IsOpen U) (hz : ∀ z ∈ U, f z = 0)
    (hmeet : ∀ l : Form E, l ≠ 0 → LinearMap.ker l ≠ LinearMap.ker q →
      ∃ z ∈ U, l z = 0) (hw : ∃ z ∈ U, q z ≠ 0) :
    ∀ x, f x = 0 := by
  obtain ⟨a, ha⟩ := hf.single_ridge_of_open_even q he ho hz hmeet
  obtain ⟨z, hu, hq⟩ := hw
  have haz := hz z hu
  rw [ha z] at haz
  have ha0 := (mul_eq_zero.mp haz).resolve_right (abs_ne_zero.mpr hq)
  simp [ha, ha0]

theorem eq_of_open {g : E → ℝ} (hf : Shallow f) (hg : Shallow g)
    {U : Set E} (ho : IsOpen U) (hz : ∀ z ∈ U, f z = g z)
    (hmeet : ∀ l : Form E, l ≠ 0 → ∃ z ∈ U, l z = 0) : f = g := by
  funext x
  exact sub_eq_zero.mp ((hf.sub hg).zero_of_open ho (fun z hu => sub_eq_zero.mpr (hz z hu)) hmeet x)

end MaxFive.Shallow
end
end

/- HorizontalLine -/
section
noncomputable section
open Filter Finset
open scoped Topology

namespace MaxFive.Horizontal

def origin : Plane := ![1,0,0]
def across : Plane := ![0,0,1]

theorem line_eval (l : Form Plane) (s d : ℝ) :
    l (point s d) = l origin + s * l axis + d * l across := by
  have h : point s d = origin + s • axis + d • across := by
    funext i
    fin_cases i <;> simp [point,origin,axis,across]
    ring
  rw [h,map_add,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul]

private theorem linear_interpolation (l : Form Plane) (s d : ℝ) :
    l (point s d) = (1-d) * l (point s 0) + d * l (point s 1) := by
  rw [line_eval,line_eval,line_eval]
  ring

theorem far_pos (a b : ℝ) (hb : 0 < b) : ∀ᶠ s : ℝ in atTop, 0 < a + s*b := by
  filter_upwards [eventually_gt_atTop (-a / b)] with s hs
  linarith only [(div_lt_iff₀ hb).mp hs]

private theorem far_pos_three (a b c d : ℝ) (hb : 0 < b) :
    ∀ᶠ s : ℝ in atTop, 0 < a+s*b ∧ 0 < a+s*b+c ∧ 0 < a+s*b+d*c := by
  filter_upwards [far_pos a b hb,far_pos (a+c) b hb,far_pos (a+d*c) b hb] with s h₀ h₁ h₂
  exact ⟨h₀,by linarith only [h₁],by linarith only [h₂]⟩

private theorem same_sign (a c : ℝ) (h : ∀ u : ℝ, 0 < u → a + u*c ≠ 0) :
    (0 ≤ a ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ c ≤ 0) := by
  rcases le_total 0 c with hc | hc
  · rcases le_total 0 a with ha | ha
    · exact Or.inl ⟨ha,hc⟩
    rcases hc.eq_or_lt with he | hp
    · exact Or.inr ⟨ha,he.ge⟩
    rcases ha.eq_or_lt with he | hn
    · exact Or.inl ⟨he.ge,hc⟩
    exact (h (-a/c) (div_pos (neg_pos.mpr hn) hp)
      (by rw [div_mul_cancel₀ _ hp.ne',add_neg_cancel])).elim
  · rcases le_total a 0 with ha | ha
    · exact Or.inr ⟨ha,hc⟩
    rcases hc.eq_or_lt with he | hn
    · exact Or.inl ⟨ha,he.ge⟩
    rcases ha.eq_or_lt with he | hp
    · exact Or.inr ⟨he.ge,hc⟩
    exact (h (-a/c) (div_pos_of_neg_of_neg (neg_neg_of_pos hp) hn)
      (by rw [div_mul_cancel₀ _ hn.ne,add_neg_cancel])).elim

private theorem affine_abs (a b c d : ℝ) (hd : 0 ≤ d)
    (h : b = 0 → ∀ u : ℝ, 0 < u → a + u*c ≠ 0) :
    ∀ᶠ s : ℝ in atTop, |a+s*b+d*c| = (1-d)*|a+s*b| + d*|a+s*b+c| := by
  rcases lt_trichotomy b 0 with hn | he | hp
  · filter_upwards [far_pos_three (-a) (-b) (-c) d (neg_pos.mpr hn)] with s hs
    obtain ⟨h₀,h₁,h₂⟩ := hs
    rw [abs_of_neg (show a+s*b+d*c < 0 by linarith only [h₂]),
      abs_of_neg (show a+s*b < 0 by linarith only [h₀]),
      abs_of_neg (show a+s*b+c < 0 by linarith only [h₁])]
    ring
  · refine Eventually.of_forall fun s => ?_
    simp only [he,mul_zero,add_zero]
    rcases same_sign a c (h he) with ⟨ha,hc⟩ | ⟨ha,hc⟩
    · rw [abs_of_nonneg (add_nonneg ha (mul_nonneg hd hc)),
        abs_of_nonneg ha, abs_of_nonneg (add_nonneg ha hc)]
      ring
    · rw [abs_of_nonpos (add_nonpos ha (mul_nonpos_of_nonneg_of_nonpos hd hc)),
        abs_of_nonpos ha, abs_of_nonpos (add_nonpos ha hc)]
      ring
  · filter_upwards [far_pos_three a b c d hp] with s hs
    rw [abs_of_pos hs.2.2, abs_of_pos hs.1, abs_of_pos hs.2.1]
    ring

private theorem ridge_interpolation (l : Form Plane) (d : ℝ) (hd : 0 ≤ d)
    (hne : l axis = 0 → ∀ u : ℝ, 0 < u → l ![1,u,u] ≠ 0) :
    ∀ᶠ s : ℝ in atTop, |l (point s d)| =
      (1-d) * |l (point s 0)| + d * |l (point s 1)| := by
  have h : l axis = 0 → ∀ u : ℝ, 0 < u → l origin + u * l across ≠ 0 := by
    intro hz u hu he
    apply hne hz (u/2) (half_pos hu)
    have hp : ![1,u/2,u/2] = point (u/2) u := by
      unfold point
      rw [show u - u/2 = u/2 by ring]
    rw [hp,line_eval,hz,mul_zero,add_zero,he]
  filter_upwards [affine_abs _ _ _ d hd h] with s hs
  simpa only [line_eval,zero_mul,one_mul,add_zero] using hs

variable {α β r k ℓ : ℝ} {E : Plane → ℝ}

/-- On the positive half of the transverse coordinate, each fixed offset
eventually obeys the affine interpolation law through offsets zero and one. -/
theorem positive_interpolation (ha : -1 < α-β) (hb : α-β < 1) (hk : 0 < k)
    (hE : Shallow E) (h : Fits α β r k ℓ E) (d : ℝ) (hd : 0 ≤ d) :
    ∀ᶠ s : ℝ in atTop, E (point s d) =
      (1-d) * E (point s 0) + d * E (point s 1) := by
  obtain ⟨S,p,a,hrep,_,_,_,hsing⟩ := hE.intrinsic_ridges
  have hlines : ∀ᶠ s : ℝ in atTop, ∀ l ∈ S, |l (point s d)| =
      (1-d) * |l (point s 0)| + d * |l (point s 1)| := by
    refine (eventually_all_finset S).mpr fun l hl => ridge_interpolation l d hd ?_
    intro hz u hu he
    obtain ⟨x,hx,Q,hQ⟩ := positive_witness ha hb hk hE h l hz u hu he
    exact hsing l hl x hx Q 0 (by simpa using hQ)
  filter_upwards [hlines] with s hs
  have hsum : ∑ l ∈ S, a l * |l (point s d)| =
      (1-d) * (∑ l ∈ S, a l * |l (point s 0)|) +
      d * (∑ l ∈ S, a l * |l (point s 1)|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hs l hl]
    ring
  rw [hrep,hrep,hrep,hsum,linear_interpolation p s d]
  ring

end MaxFive.Horizontal
end
end

/- Horizontal -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Horizontal

variable {α β r k ℓ : ℝ} {E : Plane → ℝ}

/-- Far along the seam the fifth coordinate lies strictly between the extremes. -/
theorem value_far (ha : -1 < α-β) (hb : α-β < 1) (r d : ℝ) :
    ∀ᶠ s : ℝ in atTop, value α β r s (d-s) = psi d 2 := by
  have hp : 0 < 1-α+β := by linarith
  have hm : 0 < 1+α-β := by linarith
  filter_upwards [eventually_ge_atTop (0 : ℝ),eventually_ge_atTop d,
    far_pos (1-r-β*d) _ hp,far_pos (-1+r+β*d) _ hm] with s hs hsd h₁ h₂
  have hu : r+α*s+β*(d-s) ≤ 1+s := by linarith only [h₁]
  have hv : -r-α*s-β*(d-s) ≤ -1+s := by linarith only [h₂]
  rw [value, abs_of_nonneg hs,abs_of_nonpos (sub_nonpos.mpr hsd),
    max_eq_left (hu.trans (le_max_left _ _)),max_eq_left (hv.trans (le_max_left _ _))]
  rcases le_total 2 d with up | up
  · rw [psi_of_ge (by norm_num) up,
      max_eq_left (by linarith : -1 + -(d-s) ≤ 1+s),
      max_eq_left (by linarith : 1 + -(d-s) ≤ -1+s)]
    ring
  rcases le_total d (-2) with lo | lo
  · rw [psi_of_le (by norm_num) lo,
      max_eq_right (by linarith : 1+s ≤ -1 + -(d-s)),
      max_eq_right (by linarith : -1+s ≤ 1 + -(d-s))]
    ring
  rw [psi_of_abs_le (abs_le.mpr ⟨lo,up⟩),
    max_eq_left (by linarith : -1 + -(d-s) ≤ 1+s),
    max_eq_right (by linarith : -1+s ≤ 1 + -(d-s))]
  ring

theorem platform_bounds (ha : -1 < α-β) (hb : α-β < 1) (hk : 0 < k)
    (h : Fits α β r k ℓ E) : ℓ-k ≤ -2 ∧ 2 ≤ ℓ+k := by
  obtain ⟨s,hs⟩ := (value_far ha hb r 2).exists
  obtain ⟨t,ht⟩ := (value_far ha hb r (-2)).exists
  have hu := psi_le (E ![1,s,2-s]) k
  have hv := neg_le_psi (E ![1,t,-2-t]) k
  rw [abs_of_pos hk] at hu hv
  rw [h, psi_of_ge (by norm_num) (le_refl (2 : ℝ))] at hs
  rw [h, psi_of_le (by norm_num) (le_refl (-2 : ℝ))] at ht
  constructor <;> linarith only [hs,ht,hu,hv]

private theorem inner_far (ha : -1 < α-β) (hb : α-β < 1) (hk : 0 < k)
    (h : Fits α β r k ℓ E) (d : ℝ) (hd : |d| < 2) :
    ∀ᶠ s : ℝ in atTop, E (point s d) = d - ℓ := by
  obtain ⟨lo,up⟩ := platform_bounds ha hb hk h
  obtain ⟨h₀,h₁⟩ := abs_lt.mp hd
  filter_upwards [value_far ha hb r d] with s hs
  rw [h, psi_of_abs_le hd.le] at hs
  change ℓ + psi (E (point s d)) k = d at hs
  have hi : |psi (E (point s d)) k| < k := by
    rw [abs_lt]
    constructor <;> linarith only [lo,up,h₀,h₁,hs]
  rw [psi_inner hi] at hs
  linarith only [hs]

private theorem positive_seam (ha : -1 < α-β) (hb : α-β < 1) (hk : 0 < k)
    (hE : Shallow E) (h : Fits α β r k ℓ E) (d : ℝ) (hd : 0 ≤ d) :
    ∀ᶠ s : ℝ in atTop, E (point s d) = d - ℓ := by
  filter_upwards [positive_interpolation ha hb hk hE h d hd,
      inner_far ha hb hk h 0 (by norm_num),inner_far ha hb hk h 1 (by norm_num)]
    with s hs h₀ h₁
  rw [hs,h₀,h₁]
  ring

private theorem positive_saturated (ha : -1 < α-β) (hb : α-β < 1) (hk : 0 < k)
    (hE : Shallow E) (h : Fits α β r k ℓ E) : ℓ+k = 2 := by
  have hd := (platform_bounds ha hb hk h).2
  obtain ⟨s,hs,he⟩ := ((value_far ha hb r (ℓ+k)).and
    (positive_seam ha hb hk hE h (ℓ+k) (by linarith only [hd]))).exists
  rw [h, psi_of_ge (by norm_num) hd] at hs
  change ℓ + psi (E (point s (ℓ+k))) k = 2 at hs
  rwa [he, add_sub_cancel_left, psi_of_ge hk.le (le_refl k)] at hs

def turn : Plane →ₗ[ℝ] Plane := LinearMap.pi fun i => ![coord 0,-coord 2,-coord 1] i

theorem turn_apply (δ s t : ℝ) : turn ![δ,s,t] = ![δ,-t,-s] := by
  funext i
  fin_cases i <;> rfl

theorem turned (h : Fits α β r k ℓ E) :
    Fits β α (-r) k (-ℓ) (fun y => -E (turn y)) := by
  intro s t
  change value β α (-r) s t = -ℓ + psi (-E (turn ![1,s,t])) k
  rw [turn_apply,psi_neg_left,← neg_add,← h]
  have h₁ : -r - α * -t - β * -s = -r + β*s + α*t := by ring
  have h₂ : r + α * -t + β * -s = - -r - β*s - α*t := by ring
  rw [value,value,abs_neg,abs_neg,h₁,h₂,neg_sub,
    max_comm (-1+|t|) (1+|s|),max_comm (1+|t|) (-1+|s|)]

/-- The slope bound required for the plateau argument concerns the difference
of the two fifth-coordinate coefficients only. -/
theorem saturated_of_diff (ha : -1 < α-β) (hb : α-β < 1) (hk : 0 < k)
    (hE : Shallow E) (h : Fits α β r k ℓ E) : k = 2 ∧ ℓ = 0 := by
  have up := positive_saturated ha hb hk hE h
  have lo := positive_saturated (by linarith : -1 < β-α) (by linarith) hk
    (hE.comp turn).neg (turned h)
  constructor <;> linarith only [up,lo]

theorem saturated (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : α < 1) (hb' : β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) : k = 2 ∧ ℓ = 0 :=
  saturated_of_diff (by linarith) (by linarith) hk hE h

/-- For every fixed offset from the seam, the far-end equality is exact even
beyond the two clipping thresholds. -/
theorem seam_of_diff (ha : -1 < α-β) (hb : α-β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) (d : ℝ) :
    ∀ᶠ s : ℝ in atTop, E ![1,s,d-s] = d := by
  have hℓ := (saturated_of_diff ha hb hk hE h).2
  rcases le_total 0 d with hd | hd
  · filter_upwards [positive_seam ha hb hk hE h d hd] with s hs
    rw [hℓ, sub_zero] at hs
    exact hs
  have hneg := positive_seam (by linarith : -1 < β-α) (by linarith) hk
    (hE.comp turn).neg (turned h) (-d) (neg_nonneg.mpr hd)
  have ht : Tendsto (fun s : ℝ => s-d) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+d)] with t ht
    linarith only [ht]
  filter_upwards [ht.eventually hneg] with s hs
  change -E (turn (point (s-d) (-d))) = -d - -ℓ at hs
  rw [point, turn_apply, show -(-d - (s-d)) = s by ring, neg_sub, hℓ] at hs
  linarith only [hs]

theorem seam (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : α < 1) (hb' : β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) (d : ℝ) :
    ∀ᶠ s : ℝ in atTop, E ![1,s,d-s] = d :=
  seam_of_diff (by linarith) (by linarith) hk hE h d

end MaxFive.Horizontal
end
end

