import Conjectures.Goldbach.DswStepGammaProgression.Vertical

/- Put the mandatory factors back into a face of the raw row. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
open Cut

variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {x y : Index B J} {l i : B} {j : Option J} {M : Finset B}
variable {V W : Op p (Index B J)} {c : B → Option J → Bar p}
variable [DecidableEq B]

def pin (M : Finset B) (x : Index B J) : Index B J :=
  (fun l => x.1 l + if l ∈ M then 0 else 1,x.2)

def unpin (M : Finset B) (x : Index B J) : Index B J :=
  (fun l => x.1 l - if l ∈ M then 0 else 1,x.2)

lemma unpin_pin (M : Finset B) (x : Index B J) : unpin M (pin M x) = x := by
  simp [pin,unpin]

lemma pin_unpin (hx : valid t M x) : pin M (unpin M x) = x := by
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases h : l ∈ M
  · simp [pin,unpin,h]
  simpa only [pin,unpin,ite_eq_right h] using Nat.sub_add_cancel (hx.1 l h)

lemma pin_inj (M : Finset B) : Function.Injective (pin M : Index B J → Index B J) :=
  Function.LeftInverse.injective (unpin_pin M)

lemma mass_pin (M : Finset B) (x : Index B J) :
    mass (pin M x) = mass x + ∑ i, if i ∈ M then 0 else 1 := by
  simp only [mass,pin,sum_add_distrib]

lemma valid_pin (M : Finset B) (t : ℕ) (x : Index B J) :
    valid t M (pin M x) ↔ depth x + (t:ℤ) ≤ (∑ i, if i ∈ M then 0 else 1 : ℕ) := by
  have he : degX (pin M x) = degX x := rfl
  rw [valid,he,mass_pin,depth]
  exact ⟨fun h => by omega, fun h => ⟨fun i hi => by simp [pin,hi],by omega⟩⟩

lemma ticket_pin (p : ℕ) (M : Finset B) (x y : Index B J) :
    ticket p 0 (pin M x) (pin M y) = ticket p 0 x y := by
  have h (z : Index B J) : degX (pin M z) = degX z := rfl
  have hd (z : Index B J) : depth (pin M z) = depth z - (↑(∑ i, if i ∈ M then 0 else 1 : ℕ) : ℤ) := by
    simp only [depth,h,mass_pin,Nat.cast_add]
    omega
  have he : depth (pin M y) ≤ depth (pin M x) + 0 ↔ depth y ≤ depth x + 0 := by
    rw [hd,hd]
    omega
  simp only [ticket,he,mass_pin,Nat.add_sub_add_right]

def adjust (t : ℕ) (M : Finset B) (V : Op p (Index B J)) : Op p (Index B J) :=
  1 + along p (pin M) * (V-1) * along p (unpin M) * mask p (valid t M)

lemma mask_point (p : ℕ) [Fact p.Prime] (t : ℕ) (M : Finset B) (x : Index B J) :
    mask p (valid t M) (basis p x) = if valid t M x then basis p x else 0 :=
  mask_basis _ _ _

lemma adjust_out (V : Op p (Index B J)) (hx : ¬valid t M x) :
    adjust t M V (basis p x) = basis p x := by
  rw [adjust,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.mul_apply,
    mask_point,ite_eq_right hx,map_zero,add_zero]

lemma adjust_pin (V : Op p (Index B J)) (hx : valid t M (pin M x)) :
    adjust t M V (basis p (pin M x)) = along p (pin M) (V (basis p x)) := by
  rw [adjust,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.mul_apply,
    mask_point,ite_eq_left hx,ContinuousLinearMap.mul_apply,along_basis,unpin_pin,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,one_apply_eq_self,map_sub,along_basis]
  abel

lemma adjust_live_basis (hv : Preserves 0 V) (hx : valid t M x) :
    Live (valid t M) (adjust t M V (basis p x)) := by
  generalize he : unpin M x = z
  have hz : pin M z = x := by rw [← he,pin_unpin hx]
  subst x
  rw [adjust_pin V hx]
  intro y hy
  by_cases h : ∃ w, pin M w = y
  · obtain ⟨w,rfl⟩ := h
    rw [along_coord (pin_inj M)]
    have hw := hv z w
    rw [valid_pin] at hx hy
    rw [ticket,ite_eq_right (by omega),norm_le_zero_iff] at hw
    exact hw
  exact along_miss _ h _

lemma adjust_live (hv : Preserves 0 V) {x : Space p (Index B J)} (hx : Live (valid t M) x) :
    Live (valid t M) (adjust t M V x) :=
  maps_live (F:=adjust t M V) (fun _ h => adjust_live_basis hv h) x hx

lemma adjust_rule (V : Op p (Index B J)) {x : Space p (Index B J)} (hx : Live (valid t M) x) :
    adjust t M V x = along p (pin M) (V (along p (unpin M) x)) := by
  refine on_lives (U:=adjust t M V) (V:=along p (pin M) * V * along p (unpin M)) ?_ x hx
  intro y hy
  have h := pin_unpin hy
  have hv : valid t M (pin M (unpin M y)) := by rwa [h]
  simpa only [ContinuousLinearMap.mul_apply,along_basis,h] using adjust_pin V hv

lemma adjust_preserves (hv : Preserves 0 V) (t : ℕ) (M : Finset B) :
    Preserves 0 (adjust t M V) := by
  intro x y
  by_cases hx : valid t M x
  · generalize hz : unpin M x = z
    have he : pin M z = x := by rw [← hz,pin_unpin hx]
    subst x
    rw [adjust_pin V hx]
    by_cases h : ∃ w, pin M w = y
    · obtain ⟨w,rfl⟩ := h
      rw [along_coord (pin_inj M),ticket_pin]
      exact hv _ _
    rw [along_miss _ h,norm_zero]
    exact ticket_pos _ _ _ _
  rw [adjust_out V hx]
  exact Preserves.one p B J x y

lemma along_back (M : Finset B) (v : Space p (Index B J)) :
    along p (unpin M) (along p (pin M) v) = v := by
  have he : along p (unpin M) * along p (pin M) = (1 : Op p (Index B J)) := by
    apply eq_points
    intro x
    rw [ContinuousLinearMap.mul_apply,along_basis,along_basis,unpin_pin,one_apply_eq_self]
  exact DFunLike.congr_fun he v

lemma adjust_inv (h : V*W = 1) (hw : Preserves 0 W) (t : ℕ) (M : Finset B) :
    adjust t M V * adjust t M W = 1 := by
  apply eq_points
  intro x
  change adjust t M V (adjust t M W (basis p x)) = basis p x
  by_cases hx : valid t M x
  · rw [adjust_rule V (adjust_live_basis hw hx),show adjust t M W (basis p x) = _ from adjust_rule W (live_basis p hx)]
    change along p (pin M) (V (along p (unpin M) (along p (pin M)
      (W (along p (unpin M) (basis p x)))))) = _
    rw [along_back,← ContinuousLinearMap.mul_apply V W,h,one_apply_eq_self,along_basis,along_basis,
      pin_unpin hx]
  rw [adjust_out W hx,adjust_out V hx]

lemma adjust_mask (hv : Preserves 0 V) (t : ℕ) (M : Finset B) :
    Commute (adjust t M V) (mask p (valid t M)) := by
  apply eq_points
  intro x
  change adjust t M V (mask p (valid t M) (basis p x)) = mask p (valid t M) (adjust t M V (basis p x))
  by_cases hx : valid t M x
  · rw [mask_point,ite_eq_left hx,(adjust_live_basis hv hx).fixed]
  rw [adjust_out V hx,mask_point,ite_eq_right hx,map_zero]


lemma shift_pin (hi : i ∉ M) (j : Option J) (x : Index B J) :
    shift i j (pin (insert i M) x) = pin M (raiseX j x) := by
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases hl : l = i <;> simp [shift,pin,raiseX,hl,hi]

lemma slide_pin (hi : i ∉ M) (j : Option J) (x : Index B J) (hn : 0 < n) :
    slide n i j (pin (insert i M) x) = pin M (hop i j (n-1) x) := by
  ext l
  · by_cases hl : l = i <;> simp [pin,slide,hop,raiseX,hl,hi] <;> omega
  by_cases hl : some l = j <;> simp [pin,slide,hop,raiseX,hl] <;> omega

lemma der_pin (p : ℕ) [Fact p.Prime] (hi : i ∉ M) (x : Index B J) :
    ((pin (insert i M) x).1 i:ℂ_[p]) • basis p (pin (insert i M) x) =
    along p (pin M) (der p i (basis p x)) := by
  have he : (pin (insert i M) x).1 i = x.1 i := by simp [pin]
  rw [he,der_basis,map_smul,along_basis]
  by_cases h : x.1 i = 0
  · simp [h]
  have hl : pin (insert i M) x = pin M (lower i x) := by
    refine Prod.ext (funext fun l => ?_) rfl
    by_cases hm : l = i <;> simp [pin,lower,hm,hi] <;> omega
  rw [hl]

lemma linearPart_pt (c : B → Option J → Bar p) (i : B) (x : Index B J) :
    linearPart c i (basis p x) = ∑ j, teichLift p (c i j) • basis p (raiseX j x) := by
  have he : raiseX none x = x := by simp [raiseX]
  simp only [linearPart,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,X_pt,one_apply_eq_self,Fintype.sum_option,he]

lemma dy_pin (c : B → Option J → Bar p) (hi : i ∉ M) :
    Raw.Dy c i * along p (pin (insert i M)) = along p (pin M) * (linearPart c i + der p i) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,along_basis,Raw.dy_pt,der_pin p hi,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,linearPart_pt,map_add,add_comm]
  simp only [map_sum,map_smul,along_basis,shift_pin hi]


def tailFlux (c : B → Option J → Bar p) (i : B) (j : Option J) : Op p (Index B J) :=
  ∑' r, jumpMap c i j (r+1)

lemma flux_expand (c : B → Option J → Bar p) (i : B) (j : Option J) :
    flux c i j = teichLift p (c i j) • along p (shift i j) + tailFlux c i j := by
  rw [flux,(jump_summable c i j).tsum_eq_zero_add]
  simp only [tailFlux,jumpMap,jump_zero,one_mul,pow_zero,pow_one]

lemma dy_expand (c : B → Option J → Bar p) (i : B) :
    Dy c i = Raw.Dy c i + ∑ j, tailFlux c i j := by
  simp only [Dy,Raw.Dy,flux_expand,sum_add_distrib,add_assoc]

lemma tail_pin (c : B → Option J → Bar p) (hi : i ∉ M) (j : Option J) :
    tailFlux c i j * along p (pin (insert i M)) =
      along p (pin M) * ∑' r, pulseMap c i j r := by
  have hs : Summable fun r => jumpMap c i j (r+1) :=
    (summable_nat_add_iff 1).mpr (jump_summable c i j)
  rw [tailFlux,← hs.tsum_mul_right,← (pulseMap_summable c i j).tsum_mul_left]
  apply tsum_congr
  intro r
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis,pulseMap,jumpMap,
    ContinuousLinearMap.smul_apply,along_slide,map_smul,slide_pin hi j x
      (pow_pos (Fact.out : p.Prime).pos (r+1))]

lemma new_pin (c : B → Option J → Bar p) (hi : i ∉ M) :
    Dy c i * along p (pin (insert i M)) =
      along p (pin M) * (linearPart c i + modDer c i) := by
  rw [dy_expand,add_mul,dy_pin c hi,modDer,← add_assoc,mul_add (along p (pin M))
    (linearPart c i + der p i),spill,Finset.sum_mul,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => tail_pin c hi j)


lemma along_live {v : Space p (Index B J)} (hx : Live (valid t M) v) :
    along p (pin M) (along p (unpin M) v) = v := by
  have he : (along p (pin M) * along p (unpin M) : Op p (Index B J)) v = (1:Op p (Index B J)) v := by
    refine on_lives ?_ _ hx
    intro x hg
    rw [one_apply_eq_self,ContinuousLinearMap.mul_apply,along_basis,along_basis,pin_unpin hg]
  rw [one_apply_eq_self] at he
  exact he

lemma Switch.in_row {c : B → Option (Option B) → Bar p} (S : Switch c) (hi : i ∉ M)
    {v : Space p (Index B (Option B))} (hv : Live (valid t (insert i M)) v) :
    adjust t M S.f (Raw.Dy c i v) = Dy c i (adjust t (insert i M) S.f v) := by
  have hdy : Live (valid t M) (Raw.Dy c i v) := by
    have h := Float.dy_live (t:=t) (M:=insert i M) c (mem_insert_self _ _) v hv
    rwa [erase_insert hi] at h
  have hin : along p (unpin M) (Raw.Dy c i v) =
      (linearPart c i + der p i : Op p (Index B (Option B))) (along p (unpin (insert i M)) v) := by
    have hh := congrArg (fun u => along p (unpin M) (Raw.Dy c i u)) (along_live hv)
    refine hh.symm.trans ?_
    rw [← ContinuousLinearMap.mul_apply (Raw.Dy c i),dy_pin c hi,ContinuousLinearMap.mul_apply,
      along_back]
  rw [adjust_rule S.f hdy,adjust_rule S.f hv,hin,← ContinuousLinearMap.mul_apply S.f,
    S.rule,← ContinuousLinearMap.mul_apply (Dy c i),new_pin c hi,ContinuousLinearMap.mul_apply]
  rfl

lemma Switch.intertwine {c : B → Option (Option B) → Bar p} (S : Switch c) (hi : i ∉ M) (t : ℕ) :
    adjust t M S.f * Float.delta c t M i =
      (Dy c i * mask p (valid t (insert i M))) * adjust t (insert i M) S.f := by
  change adjust t M S.f * (Raw.Dy c i * mask p (valid t (insert i M))) = _
  rw [mul_assoc (Dy c i),← (adjust_mask S.pf t (insert i M)).eq]
  ext1 v
  exact S.in_row hi (masked _ _)


lemma adjust_bound (V : Op p (Index B J)) (t : ℕ) (M : Finset B) :
    ‖adjust t M V - 1‖ ≤ ‖V-1‖ := by
  rw [adjust,add_sub_cancel_left]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Rank.Tate.norm_extend _)).trans ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (along_le p _)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (along_le p _))

lemma Switch.small_g (S : Switch c) : ‖S.g-1‖ ≤ rate p := by
  have he : S.g - 1 = -(S.f-1)*S.g := by rw [neg_mul,sub_mul,S.fg,one_mul,neg_sub]
  rw [he,neg_mul,norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) S.pg.norm).trans S.small)

lemma Preserves.travel_height {I : Type} {T : Space p I →L[ℂ_[p]] Space p (Index B J)}
    (hv : Preserves 0 V) (hf : Rank.Tate.Travel (rate p) (height M) T) :
    Rank.Tate.Travel (rate p) (height M) (V.comp T) := by
  intro i y
  apply Rank.Tate.output_bound V _ _ (pow_nonneg (rate_pos p).le _)
  intro x
  refine (mul_le_mul (hf i x) (hv x y) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [ticket]
  split
  · rw [← pow_add]
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by unfold height; omega)
  rw [mul_zero]
  exact pow_nonneg (rate_pos p).le _

namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (rawSpace quotient Chart)
variable {c c' c'' : Coeff B (Bar p)}
variable {F F' F'' : Rank.Chart.Frame B (padicValSubring p)}
variable {π : Perm (Option B)} {a : Option B → ℕ} {Q : ℕ}
variable {U : Family p B (Option B)}

variable (S : Switch c) (D : Switch c') (C : Chart F c) (E : Chart F' c')

lemma fg_apply (t : ℕ) (M : Finset B) (v : rawSpace p B) :
    adjust t M S.f (adjust t M S.g v) = v := by
  rw [← ContinuousLinearMap.mul_apply,adjust_inv S.fg S.pg,one_apply_eq_self]

lemma gf_apply (t : ℕ) (M : Finset B) (v : rawSpace p B) :
    adjust t M S.g (adjust t M S.f v) = v := by
  rw [← ContinuousLinearMap.mul_apply,adjust_inv S.gf S.pf,one_apply_eq_self]

lemma out_row (hi : i ∉ M) {v : rawSpace p B} (hv : Live (valid t (insert i M)) v) :
    adjust t M S.g (Dy c i v) =
      Raw.Dy c i (adjust t (insert i M) S.g v) := by
  have he := S.in_row hi (adjust_live S.pg hv)
  rw [fg_apply] at he
  rw [← he,gf_apply]

include S in
lemma dy_live (hi : i ∉ M) {v : rawSpace p B} (hv : Live (valid t (insert i M)) v) :
    Live (valid t M) (Dy c i v) := by
  have he := S.in_row hi (adjust_live S.pg hv)
  rw [fg_apply] at he
  rw [← he]
  apply adjust_live S.pf
  have h := Float.dy_live (t:=t) (M:=insert i M) c (mem_insert_self _ _) _ (adjust_live S.pg hv)
  rwa [erase_insert hi] at h

def project (t : ℕ) : rawSpace p B →L[ℂ_[p]] quotient p B :=
  (Float.proj C t).comp (adjust t ∅ S.g)

def lift (t : ℕ) : quotient p B →L[ℂ_[p]] rawSpace p B :=
  (adjust t ∅ S.f).comp (Float.incl C t)

def reduce (t : ℕ) (U : Family p B (Option B)) : Op p (Rank.Line.Index B) :=
  (D.project E t).comp ((U ∅).comp (S.lift C t))

lemma projected (t : ℕ) (v : rawSpace p B) :
    Live (usable t) (S.project C t v) := Float.projected C t _

lemma lifted (t : ℕ) (v : quotient p B) :
    Live (valid t ∅) (S.lift C t v) := adjust_live S.pf (Float.included C t v)

lemma project_lift {v : quotient p B} (hv : Live (usable t) v) :
    S.project C t (S.lift C t v) = v := by
  rw [project,lift,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,gf_apply]
  exact (DFunLike.congr_fun (Float.projected_incl C t) v).trans hv.fixed

lemma kill {v : rawSpace p B} (hv : Live (valid t (insert i ∅)) v) :
    S.project C t (Dy c i v) = 0 := by
  rw [project,ContinuousLinearMap.comp_apply,out_row S (notMem_empty _) hv,
    ← Float.delta_on (adjust_live S.pg hv)]
  exact DFunLike.congr_fun (Float.project_delta C t i) _

lemma pass {I : Type} (L : rawSpace p B →L[ℂ_[p]] Space p I)
    (h : ∀ i v, Live (valid t (insert i ∅)) v → L (Dy c i v) = 0)
    {x : rawSpace p B} (hx : Live (valid t ∅) x) :
    L (S.lift C t (S.project C t x)) = L x := by
  have he := Float.resolution C t _ (adjust_live S.pg hx)
  have hv (i : B) :=
    S.in_row (notMem_empty i) (Float.hom_live (t:=t) C (notMem_empty i) (adjust t ∅ S.g x))
  have hz (i : B) :
      L (adjust t ∅ S.f (Raw.Dy c i (Float.hom C t ∅ i (adjust t ∅ S.g x)))) = 0 := by
    rw [hv]
    exact h i _ (adjust_live S.pf (Float.hom_live C (notMem_empty i) _))
  have eq := congrArg (fun v => L (adjust t ∅ S.f v)) he
  simp only [fg_apply,map_add,map_sum,hz,sum_const_zero,add_zero] at eq
  exact eq.symm


lemma reduce_val (t : ℕ) (U : Family p B (Option B)) (x : quotient p B) :
    S.reduce D C E t U x = D.project E t (U ∅ (S.lift C t x)) := rfl

lemma dye (hi : i ∉ M) (h : Branch c c' t π Q a U)
    (x : rawSpace p B) (hx : Live (valid t (insert i M)) x) :
    U M (Dy c i x) = Dy c' i (U (insert i M) x) := by
  have he := h.y (insert i M) i (mem_insert_self _ _) x hx
  convert he using 3
  ext j
  by_cases hj : j=i <;> simp [hj,hi]

lemma reduce_project (h : Branch c c' t π Q a U) (x : rawSpace p B)
    (hx : Live (valid t ∅) x) :
    S.reduce D C E t U (S.project C t x) = D.project E t (U ∅ x) := by
  refine S.pass C ((D.project E t).comp (U ∅)) ?_ hx
  intro i v hv
  have he := dye (notMem_empty i) h v hv
  rw [ContinuousLinearMap.comp_apply,he]
  exact D.kill E (h.stable _ _ hv)

lemma reduce_comp (H : Switch c'') (G : Chart F'' c'') (h₁ : Branch c c' t π Q a U)
    {τ : Perm (Option B)} {P : ℕ} {a' : Option B → ℕ} {V : Family p B (Option B)}
    (h₂ : Branch c' c'' t τ P a' V) :
    S.reduce H C G t (fun M => (V M).comp (U M)) =
    (D.reduce H E G t V).comp (S.reduce D C E t U) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (D.reduce_project H E G h₂ _ (h₁.stable _ _ (S.lifted C t x))).symm

def back (t : ℕ) (U : Family p B (Option B)) : Family p B (Option B) :=
  fun M => adjust t M D.g * U M * adjust t M S.f

lemma back_active (h : Active t U) : Active t (S.back D t U) := by
  refine ⟨fun M => ((h.nuclear M).comp_left _).comp_right _,
    fun M v => adjust_live D.pg (h.range _ _),?_⟩
  intro M x hx
  simp only [back,ContinuousLinearMap.mul_apply,adjust_out S.f hx,h.input _ _ hx,map_zero]

lemma back_acts (h : Branch c c t π Q a U) (hu : Active t U) :
    (Float.retract C t).Acts (S.back S t U) := by
  have hv := S.back_active S hu
  refine ⟨fun M => Cut.supported_left (Q:=valid t M) (F:=S.back S t U M) (fun x => hv.range M x),
    fun M => Cut.supported (P:=valid t M) (F:=S.back S t U M) (hv.input M),?_⟩
  intro M i hi
  apply ContinuousLinearMap.ext
  intro x
  have hr : Live (valid t (insert i M)) (S.back S t U (insert i M) x) := hv.range _ _
  change Float.delta c t M i (S.back S t U (insert i M) x) =
    S.back S t U M (Float.delta c t M i x)
  rw [Float.delta_on hr,Float.delta,ContinuousLinearMap.comp_apply]
  simp only [back,ContinuousLinearMap.mul_apply]
  have hy := dye hi h _ (adjust_live S.pf (masked (valid t (insert i M)) x))
  rw [S.in_row hi (masked _ _),hy,S.out_row hi (h.stable _ _ (adjust_live S.pf (masked _ _))),
    ← ContinuousLinearMap.mul_apply (adjust t (insert i M) S.f), (adjust_mask S.pf _ _).eq,
    ContinuousLinearMap.mul_apply]
  have he : U (insert i M) (mask p (valid t (insert i M)) (adjust t (insert i M) S.f x)) =
      U (insert i M) (adjust t (insert i M) S.f x) :=
    DFunLike.congr_fun (Cut.supported (P:=valid t (insert i M)) (F:=U (insert i M))
      (hu.input (insert i M))) _
  rw [he]

theorem trace (h : Branch c c t π Q a U) (hu : Active t U) (hn : 1 ≤ n) :
    (∑ M, (-1:ℂ_[p])^M.card * nuclearTrace (U M ^ n)) =
      nuclearTrace (S.reduce S C C t U ^ n) := by
  refine Eq.trans ?_ ((S.back_acts C h hu).trace_power (S.back_active S hu).nuclear hn)
  refine sum_congr rfl fun M _ => congrArg (_ * ·) ?_
  have he (k : ℕ) : S.back S t U M ^ k = adjust t M S.g * (U M ^ k) * adjust t M S.f := by
    induction k with
    | zero => rw [pow_zero,pow_zero,mul_one,adjust_inv S.gf S.pf]
    | succ k ih =>
      rw [pow_succ,pow_succ,ih,back]
      simp only [mul_assoc,← mul_assoc (adjust t M S.f) (adjust t M S.g),adjust_inv S.fg S.pg,
        one_mul]
  rw [he]
  have hh := (hu.nuclear M).pow hn
  have hh' : IsNuclear (adjust t M S.g * (U M ^ n)) := hh.comp_left _
  have he' := (nuclearTrace_comp_comm hh' (adjust t M S.f)).symm
  change nuclearTrace (adjust t M S.f * (adjust t M S.g * U M ^ n)) = _ at he'
  rw [← mul_assoc,adjust_inv S.fg S.pg,one_mul] at he'
  exact he'


lemma norm_lift (t : ℕ) : ‖S.lift C t‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (adjust_preserves S.pf _ _).norm (norm_nonneg _) ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (Rank.Tate.norm_extend _) (norm_nonneg _) (Rank.Tate.norm_extend _))

lemma norm_project (t : ℕ) : ‖S.project C t‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ ?_ (norm_nonneg _) (adjust_preserves S.pg _ _).norm)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (Rank.Tate.norm_extend _) (norm_nonneg _) (Rank.Tate.norm_extend _))

lemma reduce_travel (h : Active t U)
    (hu : Rank.Tate.Travel (rate p) (height ∅) (U ∅)) :
    Rank.Tate.Travel (rate p) indexWeight (S.reduce D C E t U) := by
  have hr := (rate_pos p).le
  have hs := (rate_lt_one p).le
  have hz := (adjust_preserves D.pg t ∅).travel_height (hu.pre hr _ (S.norm_lift C t))
  have hw := Cut.travel_extend (Float.project_unit E t) hr hs hz
    (fun x => adjust_live D.pg (show Live (valid t ∅) (U ∅ (S.lift C t x)) from h.range _ _))
  have he : S.reduce D C E t U = (GpFruit.Rank.Tate.extend E.project).comp
      ((adjust t ∅ D.g).comp ((U ∅).comp (S.lift C t))) := by
    apply ContinuousLinearMap.ext
    intro x
    have hv : Live (valid t ∅) (adjust t ∅ D.g (U ∅ (S.lift C t x))) :=
      adjust_live D.pg (h.range _ _)
    rw [reduce_val,project,Float.proj,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      hv.fixed]
    rfl
  rw [he]
  exact hw

end Switch

section
variable {π : Perm J} {c' : B → Option J → Bar p} {a : J → ℕ}

def link (π : Perm J) (c : B → Option J → Bar p) (t : ℕ) (a : J → ℕ) :
    Family p B J :=
  fun M => (close p π).comp (operator c t M a)

theorem link_branch (h : Twist π (powerUp c) c')
    (ha : ∀ j, a j < p) (ht : permits p t a) :
    Branch c c' t π p a (link π c t a) := by
  have he := (step_branch c ha ht).comp (close_branch h t)
  simp only [mul_one,mul_zero,add_zero] at he
  exact he

lemma link_active (h : Twist π (powerUp c) c')
    (t : ℕ) (a : J → ℕ) : Active t (link π c t a) :=
  then_branch (step_active c t a) (close_branch h t)

lemma link_travel (π : Perm J) (c : B → Option J → Bar p)
    (t : ℕ) (a : J → ℕ) (M : Finset B) :
    Rank.Tate.Travel (rate p) (height M) (link π c t a M) := by
  intro x y
  change ‖close p π (operator c t M a (basis p x)) y‖ ≤ _
  rw [close_val,op_basis]
  exact entry_bound c t M a _ _

end
end GpFruit.Raw.Canonical

