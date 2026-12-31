import Conjectures.Liuxiv.FunctionFieldVectorFourier
import Conjectures.Liuxiv.GeneralLinearLastColumn

/-!
# Transport of the last-column Fourier coefficient

Liu 2612.0205v1, p. 63, Type A, Fourier expansion step. The mirabolic
subgroup fixes the last covector. A nonzero frequency is the last row
of a rational change of basis. Moving the basis change to the argument
of the automorphic function gives a nonzero standard coefficient.
The lowered function is again smooth and rationally mirabolic invariant.
-/

noncomputable section
namespace Liuxiv.FunctionFieldColumnTransform
open Matrix GeneralLinearLastColumn FunctionFieldVectorFourier
open FunctionFieldAdeleDuality PrincipalAdeleDiscreteness UnipotentPeriodAverage
open UnitriangularAdeleQuotient UnipotentGroupExtension

abbrev G (k F : Type*) [Field k] [Field F] [Algebra k F] (n : ℕ) :=
  GL (Fin n) (FunctionFieldAdeleRing k F)

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (n : ℕ)

def embed : GL (Fin n) F →* G k F n := GeneralLinearGroup.map (diagonalEmbedding h)

theorem embed_grow (a : GL (Fin n) F) : embed h (n+1) (grow a) = grow (embed h n a) :=
  (grow_map _ _).symm

theorem embed_insert (a : Fin n → F) :
    embed h (n+1) (insertCol (fun i => Multiplicative.ofAdd (a i))) =
      insertCol (rationalVector h n a) :=
  (insert_map (diagonalEmbedding h) (fun i => Multiplicative.ofAdd (a i))).symm

theorem act_rational (a : GL (Fin n) F) (x : Vec k F n) (hx : x ∈ points h n) :
    act (embed h n a) x ∈ points h n := by
  obtain ⟨b,rfl⟩ := (rational_iff h n x).mp hx
  change act (GeneralLinearGroup.map (diagonalEmbedding h) a)
    (onColumn (diagonalEmbedding h) (fun i => Multiplicative.ofAdd (b i))) ∈ _
  rw [act_map]
  exact rational_mem h n (fun i => (act a (fun j => Multiplicative.ofAdd (b j)) i).toAdd)

theorem change_row (b : Fin n → F) (hb : b ≠ 0) (i : Fin n) :
    ∃ a : GL (Fin n) F, ∀ x : Vec k F n,
      dot h n (Pi.single i 1) (act (embed h n a) x) = dot h n b x := by
  obtain ⟨a,ha⟩ := exists_row b hb i
  refine ⟨a,fun x => ?_⟩
  rw [dot_single,act_apply,dot]
  exact Finset.sum_congr rfl (fun j _ => by
    change diagonalEmbedding h (a.val i j) * _ = _
    rw [ha])

def mirabolic (f : G k F n → ℂ) : Prop :=
  ∀ a : GL (Fin n) F, (∀ x : Vec k F n, tip (act (embed h n a) x) = tip x) →
    ∀ g, f (embed h n a * g) = f g

theorem invariant_mirabolic (f : G k F n → ℂ)
    (hf : ∀ a g, f (embed h n a * g) = f g) : mirabolic h n f :=
  fun a _ => hf a

theorem shift (f : G k F n → ℂ) (hf : mirabolic h n f) (t : G k F n) :
    mirabolic h n (fun g => f (g*t)) :=
  fun a ha g => by simp only [mul_assoc,hf a ha]

variable (f : G k F (n+1) → ℂ) (hf : mirabolic h (n+1) f) (hl : IsLocallyConstant f)

include hf in
theorem insert_left (x : Vec k F n) (hx : x ∈ points h n) (g : G k F (n+1)) :
    f (insertCol x * g) = f g := by
  obtain ⟨a,rfl⟩ := (rational_iff h n x).mp hx
  rw [← embed_insert]
  apply hf
  intro y
  rw [embed_insert,tip_succ,tip_succ,last_fixed_insert]

include hf in
theorem grow_left (a : GL (Fin n) F) (g : G k F (n+1)) :
    f (grow (embed h n a) * g) = f g := by
  rw [← embed_grow]
  apply hf
  intro y
  rw [embed_grow,tip_succ,tip_succ,last_fixed]

def slice (t : G k F (n+1)) (x : Vec k F n) := f (insertCol x * t)

include hf hl in
theorem slice_smooth (t : G k F (n+1)) : Smooth (points h n) (slice n f t) := by
  refine ⟨hl.comp_continuous (insert_continuous.mul continuous_const),?_⟩
  intro x hx y
  rw [slice,slice,map_mul,mul_assoc,insert_left h n f hf x hx]

include hf in
theorem slice_commute (a : GL (Fin n) F) (t : G k F (n+1)) (x : Vec k F n) :
    slice n f (grow (embed h n a) * t) (act (embed h n a) x) = slice n f t x := by
  rw [slice,← mul_assoc,← commute,mul_assoc,grow_left h n f hf]
  rfl

variable (J : (Vec k F n → ℂ) → ℂ) (hJ : Normalized (points h n) J)
    (χ : AddChar (FunctionFieldAdeleRing k F) ℂ) (hn : χ ≠ 0)
    (hp : principalTrivial h χ) (hc : IsLocallyConstant χ)

def weighted (t : G k F (n+1)) (x : Vec k F n) : ℂ :=
  (χ (tip x))⁻¹ * slice n f t x

def lower (g : G k F n) : ℂ := J (weighted n f χ (grow g))

def root (F : Type*) [Field F] (m : ℕ) : Fin m → F :=
  fun i => if i.val + 1 = m then 1 else 0

theorem root_succ : root F (n+1) = Pi.single (Fin.last n) 1 := by
  funext i
  simp only [root,Pi.single_apply,Fin.ext_iff,Fin.val_last,Nat.add_right_cancel_iff]

theorem dot_root (x : Vec k F n) : dot h n (root F n) x = tip x := by
  unfold dot tip root
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

theorem weighted_twist (t : G k F (n+1)) :
    weighted n f χ t = twist h n (slice n f t) χ (root F n) := by
  funext x
  rw [weighted,twist,dot_root]

include hf hl hp hc in
theorem weighted_smooth (t : G k F (n+1)) : Smooth (points h n) (weighted n f χ t) := by
  rw [weighted_twist h]
  exact smooth_twist h n _ (slice_smooth h n f hf hl t) χ hp hc _

theorem family_lc {X : Type*} [TopologicalSpace X] (u : X → Vec k F n → ℂ)
    (hu : IsLocallyConstant fun p : X × Vec k F n => u p.1 p.2)
    (hr : ∀ a z, z ∈ points h n → ∀ y, u a (z*y) = u a y) :
    IsLocallyConstant u := by
  have := FunctionFieldVectorFourier.quotient_compact h n
  obtain ⟨K,hK,hrp⟩ :=
    compact_representatives (points h n) (pi_exhaustion (Fin n) (adele_exhaustion h))
  rw [IsLocallyConstant.iff_exists_open]
  intro a
  have ha : IsLocallyConstant fun p : X × Vec k F n => u a p.2 :=
    hu.comp_continuous (continuous_const.prodMk continuous_snd)
  have ho : IsOpen {p : X × Vec k F n | u p.1 p.2 = u a p.2} :=
    (hu.comp₂ ha Prod.mk) {z : ℂ × ℂ | z.1 = z.2}
  have hs : ({a} : Set X) ×ˢ (K : Set (Vec k F n)) ⊆
      {p : X × Vec k F n | u p.1 p.2 = u a p.2} := by
    rintro ⟨b,x⟩ ⟨hb,_⟩
    change b = a at hb
    subst b
    rfl
  obtain ⟨U,W,ho',_,ha',hw,huw⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho hs
  refine ⟨U,ho',ha' rfl,fun b hb => ?_⟩
  funext x
  obtain ⟨z,hz,y,rfl⟩ := hrp x
  rw [hr b z hz,hr a z hz]
  exact huw (a := (b,y.val)) ⟨hb,hw y.property⟩

include hf hl in
theorem slice_lc : IsLocallyConstant (slice n f) := by
  apply family_lc h n
  · exact hl.comp_continuous ((insert_continuous.comp continuous_snd).mul continuous_fst)
  exact fun a => (slice_smooth h n f hf hl a).2

include hf hl in
theorem lower_lc : IsLocallyConstant (lower n f J χ) :=
  ((slice_lc h n f hf hl).comp_continuous grow_continuous).comp
    (fun v => J (fun x => (χ (tip x))⁻¹ * v x))

include hf hl hJ hp hc in
theorem transport (t : G k F (n+1)) (a : GL (Fin n) F) (b : Fin n → F)
    (he : ∀ x : Vec k F n, tip (act (embed h n a) x) = dot h n b x) :
    J (weighted n f χ (grow (embed h n a) * t)) = J (twist h n (slice n f t) χ b) := by
  rw [← reindex h n _ J (weighted_smooth h n f hf hl χ hp hc _) hJ
    (act (embed h n a)) (act_continuous _) (act_rational h n a) (act_surj _)]
  congr 1
  funext x
  rw [weighted,twist,he,slice_commute h n f hf]

include hf hl hJ hp hc in
theorem lower_mirabolic : mirabolic h n (lower n f J χ) := by
  intro a ha g
  rw [lower,lower,map_mul]
  have he (x : Vec k F n) : tip (act (embed h n a) x) = dot h n (root F n) x := by
    rw [dot_root,ha]
  rw [transport h n f hf hl J hJ χ hp hc _ a _ he,← weighted_twist]

omit [Algebra (RatFunc k) F] in
theorem lower_shift (t : G k F (n+1)) (g : G k F n) :
    lower n (fun x => f (x*t)) J χ g = J (weighted n f χ (grow g * t)) := by
  unfold lower
  congr 1
  funext x
  simp only [weighted,slice,mul_assoc]

theorem rows (hn' : 0 < n) :
    ∃ A : (Fin n → F) → GL (Fin n) F, ∀ b, b ≠ 0 → ∀ x : Vec k F n,
        tip (act (embed h n (A b)) x) = dot h n b x := by
  have hrow (b : Fin n → F) : ∃ a : GL (Fin n) F, b ≠ 0 → ∀ x : Vec k F n,
      tip (act (embed h n a) x) = dot h n b x := by
    by_cases hb : b = 0
    · exact ⟨1,fun hne => (hne hb).elim⟩
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨a,ha⟩ := change_row h (m+1) b hb (Fin.last m)
      exact ⟨a,fun _ x => by rw [tip_succ,← dot_single h,ha]⟩
  exact Classical.axiomOfChoice hrow

include hf hl hJ hn hp hc in
theorem reconstruction (hn' : 0 < n) (t : G k F (n+1)) (h0 : J (slice n f t) = 0) :
    ∃ (S : Finset (Fin n → F)) (A : (Fin n → F) → GL (Fin n) F), 0 ∉ S ∧
      (∀ b ∈ S, ∀ x : Vec k F n, tip (act (embed h n (A b)) x) = dot h n b x) ∧
      ∀ x : Vec k F n, f (insertCol x * t) =
        ∑ b ∈ S, lower n (fun g => f (g*t)) J χ (embed h n (A b)) * χ (dot h n b x) := by
  obtain ⟨A,hA⟩ := rows h n hn'
  obtain ⟨S,hs,he⟩ := inversion_cuspidal h n _ J (slice_smooth h n f hf hl t) hJ χ hn hp hc h0
  have hh (b) (hb : b ∈ S) := hA b (by rintro rfl; exact hs hb)
  refine ⟨S,A,hs,hh,fun x => (he x).trans ?_⟩
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [lower_shift,transport h n f hf hl J hJ χ hp hc t (A b) b (hh b hb)]

include hf hl hJ hn hp hc in
theorem lower_nonzero (hn' : 0 < n) (t : G k F (n+1))
    (ht : f t ≠ 0) (h0 : J (slice n f t) = 0) :
    ∃ a : GL (Fin n) F, lower n (fun g => f (g*t)) J χ (embed h n a) ≠ 0 := by
  obtain ⟨S,A,_,_,he⟩ := reconstruction h n f hf hl J hJ χ hn hp hc hn' t h0
  by_contra! hz
  apply ht
  simpa [hz] using he 1

end Liuxiv.FunctionFieldColumnTransform
