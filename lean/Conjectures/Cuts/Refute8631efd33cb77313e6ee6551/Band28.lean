import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band28A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section MinorWalkNear. -/
section
open scoped Classical
open FiveCycle.MinorWord

namespace FiveCycle.MinorWalkNear

set_option maxHeartbeats 850000 in
private theorem enlarge {V H a b : ℕ} {x y : ℕ × ℕ} (hab : a ≤ b)
    (h : MinorNear.Near V H a x y) : MinorNear.Near V H b x y := by
  unfold MinorNear.Near at h ⊢
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hab))))

set_option maxHeartbeats 850000 in
private theorem near_self (V H a : ℕ) (x : ℕ × ℕ) : MinorNear.Near V H a x x := by
  have hz : MinorNear.det x x = 0 := by unfold MinorNear.det; ring
  simp [MinorNear.Near, hz]

variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α}
variable {P : α → ℕ × ℕ} {V H n : ℕ}

set_option maxHeartbeats 850000 in
private theorem edge (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    {e : β} (hu : e ∈ usable E R s t) :
    MinorNear.Near V H 1 (P (s e)).swap (P (t e)).swap := by
  obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp hu
  have hswap : MinorNear.det (P (s e)).swap (P (t e)).swap = -MinorNear.det (P (s e)) (P (t e)) := by
    dsimp [MinorNear.det, Prod.swap]
    ring
  refine MinorNear.one (hv' _ hs).1.le (hv' _ ht).1.le ?_
  rw [hswap, Int.natAbs_neg]
  exact he _ hu

set_option maxHeartbeats 850000 in
theorem near (hv : 0 < V) (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    (p : Word β n) (hp : p ∈ paths E R s t n) (i : Fin (n+1)) :
    MinorNear.Near V H (n+1) (P (s (p i))).swap (P (stop t p)).swap ∧
      MinorNear.Near V H (n+1) (P (t (p i))).swap (P (stop t p)).swap := by
  induction n with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact ⟨edge hv' he ((mem_path.mp hp).1 0), near_self _ _ _ _⟩
  | succ n ih =>
      obtain ⟨huse, hjoin⟩ := mem_path.mp hp
      let tail : Word β n := fun i => p i.succ
      have htail : tail ∈ paths E R s t n :=
        mem_path.mpr ⟨fun i => huse i.succ, fun i => hjoin i.succ⟩
      have hstop : stop t tail = stop t p := rfl
      cases i using Fin.cases with
      | zero =>
          have hj : t (p 0) = s (tail 0) := hjoin 0
          have ht := (ih tail htail 0).1
          rw [← hj, hstop] at ht
          have hmem := (Finset.mem_filter.mp (huse 0)).2.2
          have hmid : 0 < (P (t (p 0))).swap.1 := hv.trans (hv' _ hmem).1
          have hc := MinorNear.add hmid (edge hv' he (huse 0)) ht
          rw [show 1+(n+1) = n+1+1 by omega] at hc
          exact ⟨hc, enlarge (Nat.le_succ _) ht⟩
      | succ i =>
          have htailNear := ih tail htail i
          rw [hstop] at htailNear
          exact ⟨enlarge (Nat.le_succ _) htailNear.1, enlarge (Nat.le_succ _) htailNear.2⟩

set_option maxHeartbeats 850000 in
theorem bound (hv : 0 < V) (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    (p : Word β n) (hp : p ∈ paths E R s t n) (i : Fin (n+1)) :
    (MinorNear.det (P (stop t p)) (P (s (p i)))).natAbs ≤ 8*(n+1)*H ∧
      (MinorNear.det (P (stop t p)) (P (t (p i)))).natAbs ≤ 8*(n+1)*H := by
  have hu := (mem_path.mp hp).1
  obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp (hu i)
  have he' : stop t p ∈ E := (Finset.mem_filter.mp (hu (Fin.last n))).2.2
  obtain ⟨hstart, hend⟩ := near hv hv' he p hp i
  exact ⟨MinorFrameBox.short _ _ hv (hv' _ hs).2 (hv' _ he').2 hstart,
    MinorFrameBox.short _ _ hv (hv' _ ht).2 (hv' _ he').2 hend⟩

end FiveCycle.MinorWalkNear
end

/- Upstream section MinorPath. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPath

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}
open FiveCycle.MinorWord

set_option maxHeartbeats 850000 in
theorem start_mem {p : Word β n} (hp : p ∈ paths E R s t n) : start s p ∈ E :=
  (Finset.mem_filter.mp ((mem_path.mp hp).1 0)).2.1

set_option maxHeartbeats 850000 in
theorem stop_mem {p : Word β n} (hp : p ∈ paths E R s t n) : stop t p ∈ E :=
  (Finset.mem_filter.mp ((mem_path.mp hp).1 (Fin.last n))).2.2

set_option maxHeartbeats 850000 in
theorem iterate (k : β → ℂ) (f : α → ℂ) (n : ℕ) {x : α} (hx : x ∈ E) :
    (act E (kernel R s t k))^[n+1] f x =
    ∑ p ∈ paths E R s t n, if start s p = x then coeff k p * f (stop t p) else 0 := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_one,row k f hx,sum_one]
    simp [start,stop,coeff]
  | succ n ih =>
    rw [Function.iterate_succ_apply',row _ _ hx,sum_succ]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [ih (Finset.mem_filter.mp he).2.2]
    by_cases hs : s e = x
    · rw [if_pos hs,Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases ht : t e = start s p
      · rw [if_pos ht,if_pos ht.symm]
        simp [start,stop,coeff,Fin.prod_univ_succ,hs,mul_assoc]
      rw [if_neg ht,if_neg (Ne.symm ht),mul_zero]
    simp [start,hs]

end FiveCycle.MinorPath
end

/- Upstream section MinorDoubling. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDoubling

open FiveCycle.MinorAction
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {w C : ℝ} {f g : α → ℂ}

set_option maxHeartbeats 850000 in
theorem iterate (h : MinorAction.Symm E K) (hw : 0 ≤ w) (hc : 0 < C)
    (hf : energy E w f ≤ C) (j : ℕ) :
    energy E w (act E K f)^(2^j)*C ≤ C^(2^j)*energy E w ((act E K)^[2^j] f) := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    let q := 2^j
    have hh := (double h hw f q).trans
      (mul_le_mul_of_nonneg_right hf (nonneg hw _ _))
    rw [pow_succ',mul_comm 2 (2^j),pow_mul,pow_mul,mul_comm (2^j) 2]
    apply (mul_le_mul_iff_left₀ hc).mp
    calc
      _ = ((energy E w (act E K f))^q*C)^2 := by rw [mul_pow]; ring
      _ ≤ (C^q*energy E w ((act E K)^[q] f))^2 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg (nonneg hw _ _) _) hc.le) ih _
      _ = (C^q)^2*energy E w ((act E K)^[q] f)^2 := mul_pow _ _ _
      _ ≤ (C^q)^2*(C*energy E w ((act E K)^[2*q] f)) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by dsimp [q]; ring

set_option maxHeartbeats 850000 in
theorem bound (h : MinorAction.Symm E K) (hw : 0 ≤ w) (hc : 0 < C)
    (hf : energy E w f ≤ C) (hg : energy E w g ≤ C) (j : ℕ) :
    ‖form E w f (act E K g)‖^(2*2^j)*C ≤ C^(2*2^j)*energy E w ((act E K)^[2^j] f) := by
  let q := 2^j
  have hh := (cs hw E (act E K f) g).trans
    (mul_le_mul_of_nonneg_left hg (nonneg hw _ _))
  rw [← move h,pow_mul]
  calc
    _ ≤ (energy E w (act E K f)*C)^q*C :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hh _) hc.le
    _ = C^q*(energy E w (act E K f)^q*C) := by rw [mul_pow]; ring
    _ ≤ C^q*(C^q*energy E w ((act E K)^[q] f)) :=
      mul_le_mul_of_nonneg_left (iterate h hw hc hf j) (pow_nonneg hc.le _)
    _ = _ := by rw [← mul_assoc,← pow_add,← two_mul]

end FiveCycle.MinorDoubling
end

/- Upstream section MinorReturn. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorReturn

open FiveCycle.MinorAction FiveCycle.MinorNear FiveCycle.MinorSupport
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H : ℕ}
  {w B C : ℝ} {f g : α → ℂ} {F : Pos → ℂ}

set_option maxHeartbeats 850000 in
noncomputable def moment (E : Finset α) (K : α → α → ℂ) (P : α → Pos)
    (w : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ E.image P, energy E w ((act E K)^[q] (fibre P p))

set_option maxHeartbeats 850000 in
theorem point (h : Geometry E K P U H) (hf : ∀ x ∈ E, f x = F (P x))
    (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B) (q : ℕ) (x : α) (hx : x ∈ E) :
    ‖(act E K)^[q] f x‖^2 ≤ ↑(16*(1024*q*H+1):ℕ) * (B^2 *
      ∑ p ∈ E.image P, ‖(act E K)^[q] (fibre P p) x‖^2) := by
  let t (p : Pos) := (act E K)^[q] (fibre P p) x
  let S := rows E K P q x
  have hs : S ⊆ E.image P := Finset.filter_subset _ _
  have he : (act E K)^[q] f x = ∑ p ∈ S, F p * t p := by
    rw [expand hf _ _ _ hx]
    symm
    apply Finset.sum_subset hs
    intro p hp hn
    have hz : t p = 0 := by
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨hp,hh⟩)
    rw [hz,mul_zero]
  rw [he]
  refine (ArcCauchy.single S _).trans (mul_le_mul (by exact_mod_cast MinorSupport.card h q x hx)
    ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=S) (g:=fun p => B^2 * ‖t p‖^2) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  intro p hp
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hB p (hs hp)) _) (sq_nonneg _)

set_option maxHeartbeats 850000 in
theorem norm_energy (h : Geometry E K P U H) (hw : 0 ≤ w)
    (hf : ∀ x ∈ E, f x = F (P x)) (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B) (q : ℕ) :
    energy E w ((act E K)^[q] f) ≤ ↑(16*(1024*q*H+1):ℕ) * B^2 * moment E K P w q := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (point h hf hB q)) hw).trans_eq ?_
  unfold moment energy
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,← Finset.mul_sum]
  ring

set_option maxHeartbeats 850000 in
theorem contract (h : Geometry E K P U H) (hs : MinorAction.Symm E K)
    (hw : 0 ≤ w) (hc : 0 < C) (hf : ∀ x ∈ E, f x = F (P x))
    (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B)
    (he : energy E w f ≤ C) (hg : energy E w g ≤ C) (j : ℕ) :
    ‖form E w f (act E K g)‖^(2*2^j)*C ≤
      C^(2*2^j)*↑(16*(1024*2^j*H+1):ℕ)*B^2*moment E K P w (2^j) := by
  refine (MinorDoubling.bound hs hw hc he hg j).trans ?_
  rw [mul_assoc (C^_) _ (B^2),mul_assoc (C^_)]
  exact mul_le_mul_of_nonneg_left (norm_energy h hw hf hB _) (pow_nonneg hc.le _)

end FiveCycle.MinorReturn
end

/- Upstream section MinorPaired. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPaired

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPath FiveCycle.MinorNear FiveCycle.MinorSupport FiveCycle.MinorReturn

set_option maxHeartbeats 850000 in
noncomputable def pairs (E : Finset α) (R : Finset β) (s t : β → α) (P : α → Pos)
    (n : ℕ) :=
  ((paths E R s t n) ×ˢ (paths E R s t n)).filter fun z =>
    start s z.1 = start s z.2 ∧ P (stop t z.1) = P (stop t z.2)

set_option maxHeartbeats 850000 in
noncomputable def amplitude (w : ℝ) (k : β → ℂ) (z : Word β n × Word β n) :=
  (w:ℂ)*conj (coeff k z.1)*coeff k z.2

set_option maxHeartbeats 850000 in
theorem sum_square [DecidableEq α] (A : Finset α) (B : Finset β) (w : ℝ) (a : β → ℂ)
    (d : β → α) (hd : ∀ p ∈ B, d p ∈ A) :
    (∑ x ∈ A, (w:ℂ)*↑(‖∑ p ∈ B, if d p = x then a p else 0‖^2:ℝ)) =
    ∑ p ∈ B ×ˢ B, if d p.1 = d p.2 then (w:ℂ)*conj (a p.1)*a p.2 else 0 := by
  simp only [Complex.ofReal_pow,← Complex.mul_conj',map_sum,Finset.sum_mul,Finset.mul_sum]
  simp_rw [← Finset.sum_product' (s:=B) (t:=B)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single_of_mem (d p.2) (hd _ (Finset.mem_product.mp hp).2)]
  · by_cases he : d p.1 = d p.2 <;> simp [he]
    ring
  intro y _ hne
  simp [hne.symm]

set_option maxHeartbeats 850000 in
theorem moment_eq (E : Finset α) (R : Finset β) (s t : β → α) (P : α → Pos)
    (w : ℝ) (k : β → ℂ) (n : ℕ) :
    (moment E (kernel R s t k) P w (n+1) : ℂ) =
    ∑ z ∈ pairs E R s t P n, amplitude w k z := by
  let d (p : Word β n) := (P (stop t p),start s p)
  have he (p : Word β n) (hp : p ∈ paths E R s t n) :
      d p ∈ E.image P ×ˢ E :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem P (stop_mem hp),start_mem hp⟩
  refine Eq.trans ?_ ((sum_square _ _ w (coeff k) d he).trans ?_)
  · simp only [moment,energy,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x hx => ?_
    rw [MinorPath.iterate k _ n hx]
    have hh (u : Word β n) :
        (if start s u = x then coeff k u*fibre P p (stop t u) else 0) =
        if d u = (p,x) then coeff k u else 0 := by
      by_cases hs : start s u = x <;> by_cases ht : P (stop t u) = p <;>
        simp [d,hs,ht,fibre]
    simp_rw [hh]
  rw [pairs,Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by simp only [d,Prod.mk.injEq,and_comm,amplitude]

end FiveCycle.MinorPaired
end

/- Upstream section MinorPinned. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPinned

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPath FiveCycle.MinorNear FiveCycle.MinorRoot FiveCycle.MinorPaired

set_option maxHeartbeats 850000 in
noncomputable def pinned (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (n : ℕ) :=
  ((paths E R s t n) ×ˢ (paths E R s t n)).filter fun z =>
    start s z.1 = start s z.2 ∧ G (stop t z.1) ∧ G (stop t z.2)

set_option maxHeartbeats 850000 in
theorem mem {G : α → Prop} {z : Word β n × Word β n} :
    z ∈ pinned E R s t G n ↔ z.1 ∈ paths E R s t n ∧ z.2 ∈ paths E R s t n ∧
      start s z.1 = start s z.2 ∧ G (stop t z.1) ∧ G (stop t z.2) := by
  simp only [pinned,Finset.mem_filter,Finset.mem_product,and_assoc]

set_option maxHeartbeats 850000 in
def endAt (P : α → Pos) (g : Root) (x : α) := P x = (g.1,g.2.1)

set_option maxHeartbeats 850000 in
theorem unique {U V : ℕ} (hU : 0 < U) (hV : 0 < V) {p : Pos}
    (hu : U ≤ p.1 ∧ p.1 ≤ 16*U) (hv : V < p.2 ∧ p.2 ≤ 2*V) (hp : p.1.Coprime p.2) :
    ∃! g : Root, g ∈ roots U V ∧ p = (g.1,g.2.1) := by
  obtain ⟨d,hd,h⟩ := MinorRoot.exists_unique hU hV hu.1 hu.2 hv.1 hv.2 hp
  refine ⟨(p.1,p.2,d),⟨hd,rfl⟩,?_⟩
  rintro ⟨u,s,r⟩ ⟨hr,he⟩
  change p = (u,s) at he
  subst p
  exact congrArg (fun z => (u,s,z)) (h r hr)

set_option maxHeartbeats 850000 in
theorem group {U V : ℕ} (hU : 0 < U) (hV : 0 < V) {P : α → Pos}
    (h : ∀ x ∈ E, (U ≤ (P x).1 ∧ (P x).1 ≤ 16*U) ∧
      (V < (P x).2 ∧ (P x).2 ≤ 2*V) ∧ (P x).1.Coprime (P x).2)
    (k : β → ℂ) (w : ℝ) (n : ℕ) :
    (MinorReturn.moment E (kernel R s t k) P w (n+1):ℂ) =
      ∑ g ∈ roots U V, ∑ z ∈ pinned E R s t (endAt P g) n, amplitude w k z := by
  have eq (g : Root) :
      pinned E R s t (endAt P g) n =
      (pairs E R s t P n).filter (fun z => endAt P g (stop t z.1)) := by
    ext z
    simp only [mem,Finset.mem_filter,pairs,Finset.mem_product,endAt]
    grind
  rw [moment_eq]
  simp_rw [eq,Finset.sum_filter]
  rw [Finset.sum_comm (s:=roots U V)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hx := stop_mem (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  obtain ⟨hu,hv,hp⟩ := h _ hx
  obtain ⟨g,⟨hg,he⟩,ht⟩ := unique hU hV hu hv hp
  rw [Finset.sum_eq_single_of_mem g hg,if_pos (show endAt P g (stop t z.1) from he)]
  intro r hr hn
  exact if_neg fun he' => hn (ht r ⟨hr,he'⟩)

end FiveCycle.MinorPinned
end

/- Upstream section MinorDatum. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDatum

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}

open FiveCycle.MinorLabel FiveCycle.MinorGeometry FiveCycle.MinorWord FiveCycle.MinorPinned

set_option maxHeartbeats 850000 in
theorem use_iff {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {e : β} :
    e ∈ usable E R s t ↔ e ∈ R ∧ s e ∈ E ∧ t e ∈ E := Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem forward_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hr : ∀ a ∈ A, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) {C : Finset Vec}
    (hl : point g (left r e) ∈ C) (ht : point g (right r e) ∈ C) :
    forward r g e ∈ arrows r A Y i C := by
  obtain ⟨hm,hz,hi,ha,_⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hm).1,Finset.mem_product.mpr ⟨Finset.mem_univ _,hz⟩⟩,
      Finset.mem_product.mpr ⟨hl,ht⟩⟩,hi,ha,?_⟩
  change MinorLine.det (point g (left r e)) (point g (right r e)) = (total e.2.2.2:ℤ)*z e
  rw [← MinorFrame.det_act hU hV hg,point,point,MinorFrame.act_back hU hV hg,
    MinorFrame.act_back hU hV hg]
  exact determinant hr he

set_option maxHeartbeats 850000 in
theorem bound (hf : Family J b I P) (hV : 0 < V) (hr : ∀ a ∈ A, product (r a) = a)
    (p : Word (Edge I P m) n)
    (hp : p ∈ paths (vertices I P (m+1) U L V) (edges F r Y i A S T) (left r) (right r) n)
    (hg : endAt pos g (stop (right r) p)) (l : Fin (n+1)) :
    (MinorNear.det (g.1,g.2.1) (pos (left r (p l)))).natAbs ≤ 8*(n+1)*(2^i*Y) ∧
    (MinorNear.det (g.1,g.2.1) (pos (right r (p l)))).natAbs ≤ 8*(n+1)*(2^i*Y) := by
  unfold endAt at hg
  rw [← hg]
  refine MinorWalkNear.bound (P:=pos) (H:=2^i*Y) hV (fun x hx => Finset.mem_Ioc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2) ?_ p hp l
  intro e he
  have hm := (use_iff.mp he).1
  rw [determinant hr hm,Int.natAbs_mul,Int.natAbs_natCast,← mul_assoc]
  have hz : |z e| ≤ (Y:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).2.1)
  rw [← Int.natCast_natAbs] at hz
  exact Nat.mul_le_mul (dyad hf hm).2.le (by exact_mod_cast hz)

end FiveCycle.MinorDatum
end

/- Upstream section MinorRecode. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRecode

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open FiveCycle.MinorWord FiveCycle.MinorPinned FiveCycle.MinorPaired
variable {γ δ : Type} {E' : Finset γ} {R' : Finset δ} {s' t' : δ → γ}
  {G : α → Prop} {G' : γ → Prop} {a : α → γ} {d : β → δ}

set_option maxHeartbeats 850000 in
def Each (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (n : ℕ) (H : β → Prop) : Prop :=
  ∀ p ∈ paths E R s t n, G (stop t p) → ∀ i, H (p i)

set_option maxHeartbeats 850000 in
structure Maps (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (E' : Finset γ) (R' : Finset δ) (s' t' : δ → γ) (G' : γ → Prop)
    (n : ℕ) (a : α → γ) (d : β → δ) : Prop where
  edge : Each E R s t G n fun e =>
    d e ∈ usable E' R' s' t' ∧ s' (d e) = a (s e) ∧ t' (d e) = a (t e)
  last : ∀ x ∈ E, G x → G' (a x)

set_option maxHeartbeats 850000 in
def liftPair (d : β → δ) (z : Word β n × Word β n) :=
  (d ∘ z.1,d ∘ z.2)

variable (h : Maps E R s t G E' R' s' t' G' n a d)
include h in
set_option maxHeartbeats 850000 in
theorem single {p : Word β n} (hp : p ∈ paths E R s t n) (hg : G (stop t p)) :
    d ∘ p ∈ paths E' R' s' t' n ∧ G' (stop t' (d ∘ p)) ∧ start s' (d ∘ p) = a (start s p) := by
  have hh := h.edge p hp hg
  refine ⟨mem_path.mpr ⟨fun i => (hh i).1,?_⟩,?_,(hh 0).2.1⟩
  · intro i
    exact (hh i.castSucc).2.2.trans ((congrArg a ((mem_path.mp hp).2 i)).trans
      (hh i.succ).2.1.symm)
  rw [stop,Function.comp_apply,(hh (Fin.last n)).2.2]
  exact h.last _ (MinorPath.stop_mem hp) hg

include h in
set_option maxHeartbeats 850000 in
theorem pair {z : Word β n × Word β n} (hz : z ∈ pinned E R s t G n) :
    liftPair d z ∈ pinned E' R' s' t' G' n := by
  obtain ⟨hl,hr,he,hgl,hgr⟩ := mem.mp hz
  obtain ⟨hl',hg',he'⟩ := single h hl hgl
  obtain ⟨hr',hh',hf'⟩ := single h hr hgr
  exact mem.mpr ⟨hl',hr',he'.trans ((congrArg a he).trans hf'.symm),hg',hh'⟩

set_option maxHeartbeats 850000 in
theorem inverse {r : δ → β} (hi : Each E R s t G n (fun e => r (d e) = e))
    {z : Word β n × Word β n} (hz : z ∈ pinned E R s t G n) :
    liftPair r (liftPair d z) = z := by
  obtain ⟨hl,hr,_,hgl,hgr⟩ := mem.mp hz
  exact Prod.ext (funext (hi _ hl hgl)) (funext (hi _ hr hgr))

set_option maxHeartbeats 850000 in
theorem weight {k : β → ℂ} {k' : δ → ℂ} (w : ℝ)
    (he : Each E R s t G n (fun e => k' (d e) = k e)) {z : Word β n × Word β n}
    (hz : z ∈ pinned E R s t G n) :
    amplitude w k' (liftPair d z) = amplitude w k z := by
  obtain ⟨hl,hr,_,hgl,hgr⟩ := mem.mp hz
  have eq (p : Word β n) (hp : p ∈ paths E R s t n) (hg : G (stop t p)) :
      coeff k' (d ∘ p) = coeff k p :=
    Finset.prod_congr rfl fun i _ => he p hp hg i
  simp only [amplitude,liftPair,eq _ hl hgl,eq _ hr hgr]

end FiveCycle.MinorRecode
end

/- Upstream section MinorNormal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorNormal

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorPlace FiveCycle.MinorLabel FiveCycle.MinorAngular FiveCycle.MinorWord FiveCycle.MinorPinned

set_option maxHeartbeats 850000 in
def finish (a : Place I P m) := a.2 = (1,0)

set_option maxHeartbeats 850000 in
def pairOf (x y : Vertex I P m) : Pair := ((x.2.1,y.2.2),(y.2.1,x.2.2))

set_option maxHeartbeats 850000 in
def backward (r : ℕ → Tags I P) (g : Root) (a : Arrow I P m) : Edge I P m :=
  (a.1.1,pairOf (decode g (source r a)) (decode g (target r a)),a.1.2.1)

set_option maxHeartbeats 850000 in
noncomputable def nodes (J b y L V Z U : ℕ) (g : Root)
    (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :=
  (places I P (m+1) U L V Z g).filter fun a => check J b y g.2.1 g.2.2 a.1 a.2

set_option maxHeartbeats 850000 in
theorem back_forward (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (r : ℕ → Tags I P) (e : Edge I P m) :
    backward r g (forward r g e) = e := by
  unfold backward
  change (e.1,pairOf (decode g (encode g (left r e))) (decode g (encode g (right r e))),e.2.2) = e
  rw [decode_encode hU hV hg hf,decode_encode hU hV hg hf]
  rfl

set_option maxHeartbeats 850000 in
theorem encode_ok (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (J b y : ℕ)
    (x : Vertex I P (MinorTarget.width b+1)) :
    allow (MinorFixed.tests J b y) x ↔ check J b y g.2.1 g.2.2 (encode g x).1 (encode g x).2 :=
  physical hU hV hg J b y x _ (MinorFrame.act_back hU hV hg _)

set_option maxHeartbeats 850000 in
theorem decode_ok (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {a : Place I P (MinorTarget.width b+1)}
    (ha : a ∈ nodes J b y L V Z U g I P (MinorTarget.width b)) :
    allow (MinorFixed.tests J b y) (decode g a) := by
  rw [encode_ok hU hV hg,encode_decode hU hV hg (Finset.mem_filter.mp ha).1]
  exact (Finset.mem_filter.mp ha).2

set_option maxHeartbeats 850000 in
theorem clip_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Vertex I P m} (hx : x ∈ vertices I P m U L V)
    (hh : (MinorNear.det (g.1,g.2.1) (pos x)).natAbs ≤ Z) :
    point g x ∈ clip (Z+2) := by
  have hs := (Finset.mem_Ioc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2).2
  have hr := MinorFrameBox.coords hU hV hg (pos x) hs hh
  have h1 : (point g x).1.natAbs ≤ Z+2 := hr.1
  have h2 : (point g x).2.natAbs ≤ Z+2 := hr.2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩

end FiveCycle.MinorNormal
end

/- Upstream section MinorForward. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorForward

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorPlace FiveCycle.MinorLabel FiveCycle.MinorAngular FiveCycle.MinorWord FiveCycle.MinorPinned

open FiveCycle.MinorNormal FiveCycle.MinorDatum FiveCycle.MinorTarget FiveCycle.MinorRecode

set_option maxHeartbeats 400000 in
def span (n i Y : ℕ) := 8*(n+1)*(2^i*Y)+2

set_option maxHeartbeats 400000 in
theorem put (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) {x : Vertex I P (width b+1)}
    (hx : x ∈ vertices I P (width b+1) U L V)
    (hc : point g x ∈ clip Z) (ha : allow (MinorFixed.tests J b y) x) :
    encode g x ∈ nodes J b y L V Z U g I P (width b) := by
  have hm : encode g x ∈ places I P (width b+1) U L V Z g :=
    encode_mem hU hV hg hf hx hc
  exact Finset.mem_filter.mpr ⟨hm,(encode_ok hU hV hg J b y x).mp ha⟩

set_option maxHeartbeats 400000 in
theorem maps (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y n : ℕ) :
    Maps (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g)
      (nodes J b y L V (span n i Y) U g I P (width b))
      (arrows r A Y i (clip (span n i Y))) (source r) (target r) finish
      n (encode g) (forward r g) := by
  constructor
  · intro p hp hend l
    obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
    obtain ⟨h1,h2⟩ := MinorDatum.bound hf hV hr p hp hend l
    have cl := clip_mem hU hV hg hl h1
    have ct := clip_mem hU hV hg ht h2
    obtain ⟨hfl,hft⟩ := (test_iff (MinorFixed.tests J b y) r (p l)).mp (Finset.mem_filter.mp he).2.2.2.2
    refine ⟨use_iff.mpr ⟨forward_mem hU hV hg hr he cl ct,?_,?_⟩,rfl,rfl⟩
    · exact put hU hV hg hf hl cl hfl
    exact put hU hV hg hf ht ct hft
  intro x _ hx
  unfold endAt at hx
  simp only [finish,encode,hx,MinorFrame.back_root hU hV hg]

end FiveCycle.MinorForward
end

/- Upstream section MinorDecode. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDecode

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorPlace FiveCycle.MinorLabel FiveCycle.MinorAngular FiveCycle.MinorWord FiveCycle.MinorPinned

open FiveCycle.MinorNormal
set_option maxHeartbeats 850000 in
private theorem loc (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Place I P m} (hx : x ∈ places I P m U L V Z g) :
    MinorFrame.act g x.2 = (((pos (decode g x)).1:ℤ),((pos (decode g x)).2:ℤ)) := by
  have he := congrArg Prod.snd (encode_decode hU hV hg hx)
  exact (congrArg (MinorFrame.act g) he.symm).trans (MinorFrame.act_back hU hV hg _)

set_option maxHeartbeats 850000 in
theorem finish_decode (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Place I P m} (hx : x ∈ places I P m U L V Z g)
    (he : finish x) : endAt pos g (decode g x) := by
  have hl := loc hU hV hg hx
  unfold finish at he
  rw [he] at hl
  simp only [MinorFrame.act,dot,mul_one,mul_zero,add_zero,Prod.mk.injEq,Int.ofNat_inj] at hl
  exact Prod.ext hl.1.symm hl.2.symm

set_option maxHeartbeats 850000 in
theorem recover (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    {a : Arrow I P m} (ha : a ∈ arrows r A Y i (clip Z))
    (hl : source r a ∈ places I P (m+1) U L V Z g)
    (ht : target r a ∈ places I P (m+1) U L V Z g) :
    z (backward r g a) = a.1.2.2 ∧ forward r g (backward r g a) = a := by
  have hh := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1).1
  obtain ⟨hac,_⟩ := Finset.mem_filter.mp hh
  obtain ⟨hac₁,hac₂⟩ := Finset.mem_product.mp hac
  have hz : z (backward r g a) = a.1.2.2 := by
    apply mul_left_cancel₀ (by exact_mod_cast (MinorPieces.size hf a.1.2.1.2).1.ne' :
      (total a.1.2.1.2:ℤ) ≠ 0)
    have hd := (Finset.mem_filter.mp ha).2.2.2
    rw [← hd]
    change _ = MinorLine.det (source r a).2 (target r a).2
    rw [← MinorFrame.det_act hU hV hg,loc hU hV hg hl,loc hU hV hg ht]
    simp only [backward,z,MinorCount.det,ArcGate.t,pairOf,MinorLine.det,pos,decode,source,
      target,total_fill,hr _ hac₁,hr _ hac₂,Nat.cast_mul]
    ring
  refine ⟨hz,Prod.ext ?_ ?_⟩
  · exact Prod.ext rfl (Prod.ext rfl hz)
  have hl' := congrArg Prod.snd (encode_decode hU hV hg hl)
  have ht' := congrArg Prod.snd (encode_decode hU hV hg ht)
  exact Prod.ext hl' ht'

end FiveCycle.MinorDecode
end

/- Upstream section MinorBackward. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorBackward

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorPlace FiveCycle.MinorLabel FiveCycle.MinorAngular FiveCycle.MinorWord FiveCycle.MinorPinned

open FiveCycle.MinorNormal FiveCycle.MinorDatum FiveCycle.MinorTarget FiveCycle.MinorRecode FiveCycle.MinorDecode

set_option maxHeartbeats 400000 in
theorem maps (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y Z n : ℕ) :
    Maps (nodes J b y L V Z U g I P (width b))
      (arrows r A Y i (clip Z)) (source r) (target r) finish
      (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g) n (decode g) (backward r g) := by
  constructor
  · intro p hp _ l
    obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
    have hl' := (Finset.mem_filter.mp hl).1
    have ht' := (Finset.mem_filter.mp ht).1
    have h1 := decode_mem hU hV hg hf hl'
    have h2 := decode_mem hU hV hg hf ht'
    have hz := (recover hU hV hg hf hr he hl' ht').1
    obtain ⟨h0,hi,ha,_⟩ := Finset.mem_filter.mp he
    obtain ⟨hac,hs⟩ := Finset.mem_product.mp (Finset.mem_product.mp h0).1
    obtain ⟨hL,hS⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
    obtain ⟨hR,hN⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
    refine ⟨use_iff.mpr ⟨?_,h1,h2⟩,rfl,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hac,Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hL,hN⟩,Finset.mem_product.mpr ⟨hR,hS⟩⟩,
      Finset.mem_univ _⟩⟩,?_,hi,ha,?_⟩
    · rw [hz]
      exact (Finset.mem_product.mp hs).2
    exact (test_iff (MinorFixed.tests J b y) r (backward r g (p l))).mpr
      ⟨decode_ok (a:=source r (p l)) hU hV hg hl,decode_ok (a:=target r (p l)) hU hV hg ht⟩
  intro x hx hh
  exact finish_decode hU hV hg (Finset.mem_filter.mp hx).1 hh

set_option maxHeartbeats 400000 in
theorem undo (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y Z n : ℕ) :
    Each (nodes J b y L V Z U g I P (width b)) (arrows r A Y i (clip Z))
      (source r) (target r) finish n (fun a => forward r g (backward r g a) = a) := by
  intro p hp _ l
  obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
  exact (recover hU hV hg hf hr he (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp ht).1).2

end FiveCycle.MinorBackward
end

/- Upstream section MinorChange. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorChange

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open FiveCycle.MinorPlace FiveCycle.MinorLabel FiveCycle.MinorAngular FiveCycle.MinorWord FiveCycle.MinorPinned

open FiveCycle.MinorNormal FiveCycle.MinorTarget FiveCycle.MinorRecode FiveCycle.MinorPaired

set_option maxHeartbeats 850000 in
noncomputable def value (J b y L V U i Y n : ℕ) (g : Root)
    (A : Finset ℕ) (r : ℕ → Tags I P) (w : ℝ) : ℂ :=
  ∑ z ∈ pinned (nodes J b y L V (MinorForward.span n i Y) U g I P (width b))
    (arrows r A Y i (clip (MinorForward.span n i Y))) (source r) (target r) finish n,
      amplitude w (factor b Y i) z

set_option maxHeartbeats 850000 in
theorem change_root (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y n : ℕ) (w : ℝ) :
    (∑ z ∈ pinned (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g) n, amplitude w (scalar b Y i) z) =
      value J b y L V U i Y n g A r w := by
  have h1 := MinorForward.maps hU hV hg hf hr y i L Y n
  have h2 := MinorBackward.maps hU hV hg hf hr y i L Y (MinorForward.span n i Y) n
  have h3 := MinorBackward.undo hU hV hg hf hr y i L Y (MinorForward.span n i Y) n
  unfold value
  refine Finset.sum_bij' (fun z _ => liftPair (forward r g) z)
    (fun z _ => liftPair (backward r g) z)
    (fun _ hz => MinorRecode.pair h1 hz) (fun _ hz => MinorRecode.pair h2 hz)
    (fun _ hz => MinorRecode.inverse ?_ hz)
    (fun _ hz => MinorRecode.inverse h3 hz)
    (fun _ hz => (MinorRecode.weight w ?_ hz).symm)
  · exact fun p _ _ l => back_forward hU hV hg hf r (p l)
  exact fun p _ _ l => MinorLabel.weight r g b Y i (p l)

end FiveCycle.MinorChange
end

/- Upstream section MinorFactor. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFactor

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph

set_option maxHeartbeats 850000 in
noncomputable def fee (I : Finset ℕ) (P : ℕ → Finset ℕ) (i : ℕ) : ℝ :=
  (MinorProb.V I P)^2/↑(2^i:ℕ)

set_option maxHeartbeats 850000 in
noncomputable def mass (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) : ℝ :=
  1/(MinorProb.V I P)^m

set_option maxHeartbeats 850000 in
theorem rate_eq (hf : Family J b I P) (d : Draw I P m) (i : ℕ) :
    fee I P i * mass I P (m+1) * rate i d = μ d := by
  have hp := (MinorPieces.size hf d.2).1
  have hn := zero_lt_one.trans_le (MinorVertex.one_le hf)
  unfold fee mass rate μ MinorProb.prob
  rw [pow_succ]
  field_simp
  rw [pow_succ']

set_option maxHeartbeats 850000 in
theorem combine (hf : Family J b I P) (e : Edge I P m) (i Y : ℕ)
    (u v : ℂ) (h : conj u*v = (wt D B e.2.1:ℂ)) :
    (fee I P i:ℂ)*((mass I P (m+1):ℂ)*conj u*scalar b Y i e*v) =
      phase b Y e*((wt D B e.2.1:ℂ)*(μ e.2.2:ℂ)) := by
  rw [← h,← rate_eq hf _ i,Complex.ofReal_mul,Complex.ofReal_mul,scalar]
  ring

set_option maxHeartbeats 850000 in
theorem subset (h : Box b N k v y L V S T D B) (F : Tests I P (m+1))
    (r : ℕ → Tags I P) (A : Finset ℕ) (Y i : ℕ) :
    edges F r Y i A S T ⊆ edges F r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)) := by
  apply Finset.filter_subset_filter
  have hp := Finset.product_subset_product h.left h.right
  exact Finset.product_subset_product (Finset.Subset.refl _)
    (Finset.product_subset_product (Finset.product_subset_product hp hp) (Finset.Subset.refl _))

end FiveCycle.MinorFactor
end

/- Upstream section MinorUnique. -/
section
open scoped BigOperators Classical
open FiveCycle.BandFamily FiveCycle.TagChoice FiveCycle.MinorArray

namespace FiveCycle.MinorUnique

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
private def slots (A : Arr I P m) (i : ↥I) : Finset ↥(P i.val) :=
  Finset.univ.image (fun j => A j i)

set_option maxHeartbeats 850000 in
private theorem card_slots (A : Arr I P m) (hA : Unique A) (i : ↥I) :
    (slots A i).card = m := by
  rw [slots, Finset.card_image_of_injective _ (hA i), Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 850000 in
private theorem total_eq_prod_slots (A : Arr I P m) (hA : Unique A) :
    total A = ∏ i : ↥I, ∏ p ∈ slots A i, p.val := by
  unfold total TagChoice.product
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ =>
    (Finset.prod_image (f := Subtype.val) (hA i).injOn).symm

set_option maxHeartbeats 850000 in
private theorem slot_dvd (A : Arr I P m) (i : ↥I) (j : Fin m) : (A j i).val ∣ total A :=
  (Finset.dvd_prod_of_mem (fun k : ↥I => (A j k).val) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => product (A k)) (Finset.mem_univ j))

set_option maxHeartbeats 850000 in
theorem eq_of_dvd {J b W u : ℕ} (h : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ W) (A A' : Arr I P m) (hA : Unique A) (hA' : Unique A')
    (hd : total A' ∣ total A * u) (hu : ∀ p : ℕ, p.Prime → p ≤ W → ¬ p ∣ u) :
    total A' = total A ∧ ∀ i, Set.range (fun j => A' j i) = Set.range (fun j => A j i) := by
  have he (i : ↥I) : slots A' i = slots A i := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      have hprime := MinorTag.is_prime h (A' j) i
      have hle := hW i i.property _ (A' j i).property
      have hpA := (hprime.dvd_mul.mp ((slot_dvd A' i j).trans hd)).resolve_right
        (hu _ hprime hle)
      obtain ⟨k, _, hk⟩ := (hprime.prime.dvd_finsetProd_iff (fun k => product (A k))).mp hpA
      obtain ⟨r, hr⟩ := (MinorTag.product_dvd_iff h (A k) _ hprime).mp hk
      have hir : i = r := by
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (BandFamily.disjoint h hg i.property r.property hne)
          (A' j i).property (hr.symm ▸ (A k r).property)
      subst r
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Subtype.ext hr.symm⟩
    · rw [card_slots A hA, card_slots A' hA']
  refine ⟨?_, ?_⟩
  · rw [total_eq_prod_slots A hA, total_eq_prod_slots A' hA']
    exact Finset.prod_congr rfl fun i _ => by rw [he i]
  · intro i
    ext x
    have hx : x ∈ slots A' i ↔ x ∈ slots A i := by rw [he i]
    simpa only [slots, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hx

end FiveCycle.MinorUnique
end

/- Upstream section MinorVector. -/
section
open scoped Classical
open FiveCycle.BandFamily FiveCycle.MinorVertex FiveCycle.MinorCell FiveCycle.MinorArray

namespace FiveCycle.MinorVector

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def vec (S T : Finset ℕ) (D B : ℕ → ℝ) (x : Vertex I P m) : ℂ :=
  if x.2.1 ∈ S ∧ x.2.2 ∈ T then ((D x.2.1*B x.2.2:ℝ):ℂ) else 0

variable {J b N k v y L V : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem size (h : Box b N k v y L V S T D B) (x : Vertex I P m) :
    ‖vec S T D B x‖ ≤ (b:ℝ)^4 := by
  unfold vec
  split
  · rename_i hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h.size _ hx.1 _ hx.2
  · simp only [norm_zero]
    positivity

set_option maxHeartbeats 850000 in
private theorem eq_of_pos_nz (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 1 ≤ BandGrid.g J b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v)
    {x x' : Vertex I P m} (hx : MinorArray.Unique x.1) (hx' : MinorArray.Unique x'.1)
    (he : pos x = pos x') (hnz : vec S T D B x ≠ 0) : vec S T D B x = vec S T D B x' := by
  have hmem : x.2.1 ∈ S ∧ x.2.2 ∈ T := by
    by_contra hn
    exact hnz (if_neg hn)
  have hD : D x.2.1 ≠ 0 := by
    intro hd
    apply hnz
    simp [vec, hmem, hd]
  have hr := h.roughL _ hmem.1 hD
  have hnot (p : ℕ) (hp : p.Prime) (hpW : p ≤ 2^v) : ¬ p ∣ x.2.1 :=
    hp.coprime_iff_not_dvd.mp (MinorDet.small hr hp.pos hpW).symm
  have hfirst : total x.1 * x.2.1 = total x'.1 * x'.2.1 := congrArg Prod.fst he
  have hdvd : total x'.1 ∣ total x.1 * x.2.1 := by
    rw [hfirst]
    exact dvd_mul_right _ _
  have ht := (MinorUnique.eq_of_dvd hf hg hW x.1 x'.1 hx hx' hdvd hnot).1
  have hu : x.2.1 = x'.2.1 :=
    Nat.eq_of_mul_eq_mul_left (MinorPieces.size hf x.1).1 (by simpa only [ht] using hfirst)
  have hs : (pos x).2 = (pos x').2 := congrArg Prod.snd he
  change x.2.2 = x'.2.2 at hs
  simp only [vec, hu, hs]

set_option maxHeartbeats 850000 in
theorem const (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 1 ≤ BandGrid.g J b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v) (m U : ℕ) :
    ∃ F : (ℕ × ℕ) → ℂ, ∀ x ∈ vertices I P m U L V, vec S T D B x = F (pos x) := by
  let E := vertices I P m U L V
  let F (z : ℕ × ℕ) : ℂ :=
    if hz : ∃ y ∈ E, pos y = z ∧ vec S T D B y ≠ 0 then
      vec S T D B (Classical.choose hz)
    else 0
  refine ⟨F, ?_⟩
  intro x hx
  by_cases hs : ∃ y ∈ E, pos y = pos x ∧ vec S T D B y ≠ 0
  · have hchosen := Classical.choose_spec hs
    have hu : MinorArray.Unique x.1 := (Finset.mem_filter.mp hx).2.1
    have hv : MinorArray.Unique (Classical.choose hs).1 :=
      (Finset.mem_filter.mp hchosen.1).2.1
    simp only [F, dif_pos hs]
    exact (eq_of_pos_nz h hf hg hW hv hu hchosen.2.1 hchosen.2.2).symm
  · simp only [F, dif_neg hs]
    by_contra hn
    exact hs ⟨x, hx, rfl, hn⟩

end FiveCycle.MinorVector
end

/- Upstream section MinorEnds. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorEnds

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph

open FiveCycle.MinorVector

set_option maxHeartbeats 850000 in
theorem inside (D B : ℕ → ℝ) {e : Edge I P m} (he : e ∈ edges F r Y i A S T) :
    conj (vec S T D B (left r e)) * vec S T D B (right r e) = (wt D B e.2.1:ℂ) := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2).1
  obtain ⟨hu,hn⟩ := Finset.mem_product.mp hl
  obtain ⟨hx,hs⟩ := Finset.mem_product.mp hr
  simp only [vec,right,left,rev,Prod.fst_swap,Prod.snd_swap,hu,hn,hx,hs,and_self,ite_true,
    map_mul,Complex.conj_ofReal,wt,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 850000 in
theorem outside (D B : ℕ → ℝ) {e : Edge I P m} {S' T' : Finset ℕ}
    (he : e ∈ edges F r Y i A S' T') (hn : e ∉ edges F r Y i A S T) :
    vec S T D B (left r e) = 0 ∨ vec S T D B (right r e) = 0 := by
  by_cases h : e.2.1.1.1 ∈ S ∧ e.2.1.2.2 ∈ T
  · right
    have hh : ¬ (e.2.1.2.1 ∈ S ∧ e.2.1.1.2 ∈ T) := by
      intro hx
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
      apply hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp ha).1,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.1,hx.2⟩,
          Finset.mem_product.mpr ⟨hx.1,h.2⟩⟩,Finset.mem_univ _⟩⟩,hb⟩
    exact if_neg hh
  exact Or.inl (if_neg h)

end FiveCycle.MinorEnds
end

/- Upstream section MinorPrimitive. -/
section
open FiveCycle.MinorCell FiveCycle.MinorCount FiveCycle.ArcGate

namespace FiveCycle.MinorPrimitive

variable {b N k v y L V a c : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

set_option maxHeartbeats 850000 in
theorem left (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) {p : Pair}
    (hp : p ∈ layer a c S T D B z) (Δ : ℕ) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 2^v) :
    (Δ*c*p.1.1).Coprime p.2.2 := by
  have hz0 := (MinorCount.reversible h ha ha' hc hc' hac hz hp).1
  obtain ⟨hp0, hw, he⟩ := Finset.mem_filter.mp hp
  have hs := (Finset.mem_product.mp (Finset.mem_product.mp hp0).2).2
  simp only [MinorCount.wt, mul_ne_zero_iff] at hw
  have hs' := h.roughR _ hs hw.2.2
  have hlim := (MinorCount.limits h).1
  have ht : t c a (p.2.1*p.2.2) (p.1.2*p.1.1) = -z := by
    unfold MinorCount.det t at he
    unfold t
    push_cast at he ⊢
    linear_combination -he
  have ht0 : t c a (p.2.1*p.2.2) (p.1.2*p.1.1) ≠ 0 := by
    rw [ht]
    exact neg_ne_zero.mpr hz0
  have htw : |t c a (p.2.1*p.2.2) (p.1.2*p.1.1)| ≤ (↑(2^v:ℕ):ℤ) := by
    rw [ht, abs_neg]
    exact hz.trans (Int.ofNat_le.mpr (by omega))
  have hsu := MinorDet.coprime hs' ht0 htw
  have hsc := MinorDet.small hs' hc (by omega : c ≤ 2^v)
  have hsΔ := MinorDet.small hs' hΔ hΔ'
  exact (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨hsΔ,hsc⟩,hsu⟩).symm

end FiveCycle.MinorPrimitive
end

/- Upstream section MinorBoth. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorBoth

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph

open FiveCycle.MinorGeometry
set_option maxHeartbeats 850000 in
theorem first (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r (2^y) i (tags I P y) S T) (hw : wt D B e.2.1 ≠ 0) :
    left r e ∈ vertices I P (m+1) (2^i*2^y*L) L V := by
  obtain ⟨hem,hz,_,⟨hu,_,hu'⟩,_⟩ := Finset.mem_filter.mp he
  obtain ⟨hac,hp⟩ := Finset.mem_product.mp hem
  obtain ⟨hac',hcop⟩ := Finset.mem_filter.mp hac
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac'
  obtain ⟨hpa,_⟩ := Finset.mem_product.mp hp
  obtain ⟨hh,hg'⟩ := Finset.mem_product.mp hpa
  have hs := h.right (Finset.mem_product.mp hg').2
  have hl := h.left (Finset.mem_product.mp hh).1
  have hprod := MinorPieces.size hf e.2.2.2
  have hd := dyad hf he
  have hA := PairTags.bounds hf hg y _ ha
  have hC := PairTags.bounds hf hg y _ hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨hl,hs⟩⟩,(unique_fill _ _ _).mpr ⟨hu,hu'⟩,?_⟩
  rw [position hr he]
  refine ⟨MinorPrimitive.left h ((large h hb).trans_le hA.2.1) hA.2.2.1 hC.1 hC.2.2.1 hcop
      (z:=z e) (abs_le.mpr (Finset.mem_Icc.mp hz)) (p:=e.2.1)
      (Finset.mem_filter.mpr ⟨hpa,hw,rfl⟩) _ hprod.1
      (hprod.2.trans (Nat.pow_le_pow_right (by decide) hv)),?_,?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul hd.1 hC.2.1) (Finset.mem_Ioc.mp hl).1.le
  refine (Nat.mul_le_mul (Nat.mul_le_mul hd.2.le hC.2.2.1.le) (Finset.mem_Ioc.mp hl).2).trans ?_
  calc
    _ = 8*(2^i*2^y*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

set_option maxHeartbeats 850000 in
theorem both (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r (2^y) i (tags I P y) S T) (hw : wt D B e.2.1 ≠ 0) :
    left r e ∈ vertices I P (m+1) (2^i*2^y*L) L V ∧
    right r e ∈ vertices I P (m+1) (2^i*2^y*L) L V := by
  refine ⟨first h hf hg hb hv hr he hw,first h hf hg hb hv hr (reverse_mem e he) ?_⟩
  simpa only [wt,rev,Prod.fst_swap,Prod.snd_swap,mul_comm] using hw

end FiveCycle.MinorBoth
end

/- Upstream section MinorIdentity. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorIdentity

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph

open FiveCycle.MinorVector FiveCycle.MinorAction FiveCycle.MinorEnds FiveCycle.MinorFactor
set_option maxHeartbeats 850000 in
theorem identity (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (F : Tests I P (m+1)) (i : ℕ) :
    MinorLayer.sum b (2^y) (tags I P y) (MinorMask.coeff S T D B (MinorPieces.piece F r i)) =
      (fee I P i:ℂ)*form (vertices I P (m+1) (2^i*2^y*L) L V) (MinorFactor.mass I P (m+1))
        (vec S T D B) (act (vertices I P (m+1) (2^i*2^y*L) L V)
          (K F r b (2^y) i (tags I P y) (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V))) (vec S T D B)) := by
  rw [flat,K,MinorPush.expand,Finset.mul_sum]
  have hs := MinorFactor.subset h F r (tags I P y) (2^y) i
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · refine Finset.sum_congr rfl fun e he => ?_
    have heq := MinorFactor.combine hf e i (2^y) _ _ (inside D B he)
    split
    · exact heq.symm
    next hn =>
      have hw : wt D B e.2.1 = 0 := by
        by_contra hh
        exact hn (MinorBoth.both h hf hg hb hv hr he hh)
      simp [hw]
  intro e he hn
  rcases outside D B he hn with hl | hr'
  · simp [hl]
  simp [hr']

end FiveCycle.MinorIdentity
end

/- Upstream section MinorSaving. -/
section
namespace FiveCycle.MinorSaving

set_option maxHeartbeats 850000 in
private theorem linear_le (n : ℕ) (hn : 8 ≤ n) : 16*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [pow_succ]
      exact (show 16*(n+1) ≤ (16*n)*2 by omega).trans (Nat.mul_le_mul_right 2 ih)

set_option maxHeartbeats 850000 in
private theorem support {n q H : ℕ} (hn : 32 ≤ n) (hq : n = 2*q)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^n) : 16*(16*(1024*q*H+1)) ≤ 4^n := by
  have hH' : H ≤ (2:ℕ)^q := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [← pow_mul, mul_comm q 2, ← hq]
  have hqH : 1 ≤ q*H := Nat.mul_pos (by omega) hH
  have hC : 16*(1024*q*H+1) ≤ n*2^n := calc
    _ ≤ 16*(1024*q*H+q*H) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hqH _)
    _ = 16400*(q*H) := by ring
    _ ≤ 32768*(q*H) := Nat.mul_le_mul_right _ (by decide)
    _ = n*((2:ℕ)^14*H) := by rw [hq]; ring
    _ ≤ n*((2:ℕ)^14*2^q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH')
    _ = n*2^(14+q) := by rw [pow_add]
    _ ≤ n*2^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 16*(n*2^n) := Nat.mul_le_mul_left _ hC
    _ = (16*n)*2^n := by rw [mul_assoc]
    _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ (linear_le n (by omega))
    _ = _ := (mul_pow (2 : ℕ) 2 n).symm

set_option maxHeartbeats 850000 in
theorem bound {b U V H n q : ℕ} {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ)
    (hb : 1 ≤ b) (hU : 0 < U) (hV : 0 < V) (hn : 32 ≤ n) (hq : n = 2*q)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^n)
    (hm : μ*(b:ℝ)^(26*n) ≤ 16*(U:ℝ)*V)
    (hc : x^n * (16*(U:ℝ)*V*(b:ℝ)^8) ≤
      (16*(U:ℝ)*V*(b:ℝ)^8)^n * ↑(16*(1024*q*H+1):ℕ) * ((b:ℝ)^4)^2 * μ) :
    x ≤ 64*(U:ℝ)*V/(b:ℝ)^18 := by
  let B : ℝ := b
  let W : ℝ := 16*(U:ℝ)*V
  let E : ℝ := W*B^8
  let C : ℝ := ↑(16*(1024*q*H+1):ℕ)
  have hB : 0 < B := by
    change (0 : ℝ) < (b : ℝ)
    exact_mod_cast (show 0 < b by omega)
  have hW : 0 < W := by unfold W; positivity
  have hE : 0 < E := mul_pos hW (pow_pos hB _)
  have hCp : 0 ≤ C := Nat.cast_nonneg _
  have hCn : C ≤ (4:ℝ)^n := by
    have hh := (Nat.le_mul_of_pos_left (16*(1024*q*H+1)) (by decide : 0 < 16)).trans
      (support hn hq hH hpow)
    dsimp only [C]
    exact_mod_cast hh
  have hs : (x*B^26)^n ≤ (4*E)^n := by
    apply (mul_le_mul_iff_left₀ hE).mp
    calc
      _ = (x^n*E)*B^(26*n) := by rw [mul_pow x (B^26) n, pow_mul B 26 n]; ring
      _ ≤ (E^n*C*(B^4)^2*μ)*B^(26*n) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hB.le _)
      _ = E^n*(B^4)^2*(C*(μ*B^(26*n))) := by ring
      _ ≤ E^n*(B^4)^2*((4:ℝ)^n*W) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hCn hm (mul_nonneg hμ (pow_nonneg hB.le _)) (by positivity))
          (mul_nonneg (pow_nonneg hE.le _) (sq_nonneg _))
      _ = _ := by
        rw [mul_pow (4:ℝ) E n, show (B^4)^2 = B^8 from (pow_mul B 4 2).symm]
        change E^n*B^8*((4:ℝ)^n*W) = ((4:ℝ)^n*E^n)*(W*B^8)
        ring
  have hr : x*B^26 ≤ 4*E :=
    (pow_le_pow_iff_left₀ (mul_nonneg hx (pow_nonneg hB.le _))
      (mul_nonneg (by positivity) hE.le) (by omega : n ≠ 0)).mp hs
  apply (le_div_iff₀ (pow_pos hB 18)).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hB 8)).mp
  calc
    _ = x*B^26 := by rw [mul_assoc, ← pow_add]
    _ ≤ 4*E := hr
    _ = _ := by unfold E W B; ring

end FiveCycle.MinorSaving
end

/- Upstream section MinorBilinear. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorBilinear

open FiveCycle.MinorAction FiveCycle.MinorNear FiveCycle.MinorSupport FiveCycle.MinorReturn
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H b V j : ℕ}
  {w : ℝ} {f g : α → ℂ} {F : Pos → ℂ}

set_option maxHeartbeats 850000 in
theorem bound (h : Geometry E K P U H) (hs : MinorAction.Symm E K)
    (hw : 0 ≤ w) (hb : 1 ≤ b) (hV : 0 < V) (hn : 32 ≤ 2*2^j)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^(2*2^j))
    (hf : ∀ x ∈ E, f x = F (P x)) (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ (b:ℝ)^4)
    (he : energy E w f ≤ 16*(U:ℝ)*V*b^8) (hg : energy E w g ≤ 16*(U:ℝ)*V*b^8)
    (hm : moment E K P w (2^j)*(b:ℝ)^(26*(2*2^j)) ≤ 16*(U:ℝ)*V) :
    ‖form E w f (act E K g)‖ ≤ 64*(U:ℝ)*V/b^18 := by
  have hU := h.pos
  exact MinorSaving.bound (norm_nonneg _) (Finset.sum_nonneg fun _ _ => nonneg hw _ _)
    hb hU hV hn rfl hH hpow hm (contract h hs hw (by positivity) hf hB he hg j)

end FiveCycle.MinorBilinear
end

/- Upstream section MinorTransfer. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorTransfer

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph

open FiveCycle.MinorVector FiveCycle.MinorAction FiveCycle.MinorFactor FiveCycle.MinorReturn

set_option maxHeartbeats 850000 in
noncomputable def ret (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (b y i L V q : ℕ) :=
  moment (vertices I P (m+1) (2^i*2^y*L) L V)
    (K F r b (2^y) i (tags I P y) (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V))) pos
    (MinorFactor.mass I P (m+1)) q

set_option maxHeartbeats 850000 in
private theorem scale {x : ℂ} {d Y : ℕ} (hV : 0 ≤ MinorProb.V I P)
    (ht : MinorProb.V I P ≤ b) (hb : 1 ≤ b) (hd : 0 < d)
    (hh : ‖x‖ ≤ 64*↑(d*Y*L:ℕ)*V/(b:ℝ)^18) :
    ‖(↑((MinorProb.V I P)^2/(d:ℝ)):ℂ)*x‖ ≤ 238*(L:ℝ)*V*Y/b^16 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hV ht 2)
    (by positivity : 0 ≤ (d:ℝ))) hh (norm_nonneg _) (by positivity)).trans ?_
  push_cast
  calc
    _ = 64*(L:ℝ)*V*Y/b^16 := by field_simp
    _ ≤ _ := by gcongr; norm_num

set_option maxHeartbeats 850000 in
theorem transfer (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (ht : MinorProb.V I P ≤ b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {j : ℕ} (hn : 32 ≤ 2*2^j)
    (hp : (2^i*2^y)^2 ≤ 2^(2*2^j))
    (hm : ret F r b y i L V (2^j)*(b:ℝ)^(26*(2*2^j)) ≤ 16*↑(2^i*2^y*L:ℕ)*V) :
    ‖MinorLayer.sum b (2^y) (tags I P y) (MinorMask.coeff S T D B (MinorPieces.piece F r i))‖ ≤
      238*(L:ℝ)*V*↑(2^y:ℕ)/b^16 := by
  let U := 2^i*2^y*L
  let E := vertices I P (m+1) U L V
  have hv' := zero_lt_one.trans_le (MinorVertex.one_le hf)
  obtain ⟨_,_,hl,hV⟩ := limits h
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  obtain ⟨G,hG⟩ := MinorVector.const h hf (by omega) hW (m+1) U
  have hB (p) (hp : p ∈ E.image pos) : ‖G p‖ ≤ (b:ℝ)^4 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    rw [← hG x hx]
    exact MinorVector.size h _
  have he := MinorVertex.energy (m:=m+1) (U:=U) (L:=L) (V:=V) hf (vec S T D B)
    (fun x _ => MinorVector.size h x)
  rw [MinorIdentity.identity h hf hg hb hv hr]
  refine scale hv'.le ht hb (by positivity) ?_
  exact MinorBilinear.bound (MinorGeometry.geometry hf hr (by positivity) _ _ _ _ _ _ _)
    (MinorGraph.symm _ _ _ _ _ _ _ _ _) (by unfold MinorFactor.mass; positivity) hb hV hn
    (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) hp hG hB he he hm

end FiveCycle.MinorTransfer
end
