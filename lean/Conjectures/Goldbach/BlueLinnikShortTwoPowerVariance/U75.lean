import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R12
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R04
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U74
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger075 for the common LinnikFiveUnconditional environment.

/- BilobaForm -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

namespace Biloba
open Mulberry
variable {a b h : ℝ}

variable (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ)
    (K : (Fin d × Fin d) × Fin d → ℝ)

lemma spring_centre {u : Fin d → ℝ} (hu : valid u) (i : Fin d) :
    spring σ (centre u) i ^ 2 ≤ 1 := by
  have ht : (centre u i-centre u (σ i))^2 ≤ 1 := by
    rw [centre,centre,sub_sub_sub_cancel_right]
    obtain ⟨a,b⟩ := hu.2 i
    obtain ⟨c,e⟩ := hu.2 (σ i)
    linarith only [mul_nonneg (show 0 ≤ 1-(u i-u (σ i)) by linarith)
      (show 0 ≤ 1+(u i-u (σ i)) by linarith)]
  rw [spring,mul_pow,sq_sqrt (by norm_num : 0 ≤ (3/4:ℝ))]
  linarith only [ht]

def base (hk : (𝔼 p, K p ^ 2) ≤ 1) : Sheet d where
  K := level K
  side := fun _ _ => 0
  wave := fun v => centre v
  mass_le := (level_norm K).trans_le hk
  side_le := by intros;norm_num
  wave_le := by
    intro v hv
    have : NeZero d := ⟨hv.1⟩
    simp [centre_eq]

def filtered (hk : (𝔼 p, Tamarack.triple σ K p ^ 2) ≤ 1) : Sheet d where
  K := channel σ (Tamarack.triple σ K)
  side := fun v => spring σ (centre v)
  wave := fun v => pre σ (centre v)
  mass_le := (channel_norm σ _).trans hk
  side_le := fun hv => spring_centre σ hv
  wave_le := by
    intro v hv
    have : NeZero d := ⟨hv.1⟩
    rw [←centre_eq,spring_energy]
    exact pre_le ..

def cubic (f : Fin d → ℝ) :=
  𝔼 p, K p * (f p.1.1 * f p.1.2 * f p.2)

lemma base_value (hk : (𝔼 p, K p ^ 2) ≤ 1) :
    (base K hk).value u = cubic K (centre u) :=
  level_value (centre u) K (square (centre u))

lemma filtered_value (hk : (𝔼 p, Tamarack.triple σ K p ^ 2) ≤ 1) :
    (filtered σ K hk).value u = cubic K (centre u) := by
  have he := Tamarack.three σ (pre σ (centre u)) (pre σ (centre u)) (pre σ (centre u)) K
  rw [pre_eq] at he
  exact (channel_value σ (centre u) (Tamarack.triple σ K)
    (square (pre σ (centre u)))).trans he.symm

end Biloba

end
end Linnik2.Finch.Gannet.Canopy

end

/- BalsamUnion -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue
end
end Linnik2.Balsam

end

/- BalsamSignal -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue
open Biloba (spring head pre)

def line (f g : I → ℝ) := fun i (b : Bool) => if b then f i else g i

def send (f g : I → ℝ) := fun p => √2*block (line f g) p

lemma line_dot (f g x y : I → ℝ) :
    dot (block (line f g)) (block (line x y)) = (dot f x + dot g y)/2 := by
  rw [dot_block]
  simp_rw [dot_bool]
  simp [line,expect_add_distrib,←expect_div,dot]

lemma send_value (f g x y : I → ℝ) :
    √2*dot (send f g) (block (line x y)) = dot f x + dot g y := by
  have he : dot (send f g) (block (line x y)) =
      √2*dot (block (line f g)) (block (line x y)) := by
    simp only [dot,send,mul_assoc,←mul_expect]
  rw [he,←mul_assoc,←sq,sq_sqrt (by norm_num),line_dot]
  ring

lemma send_norm (f g : I → ℝ) :
    dot (send f g) (send f g) = dot f f + dot g g := by
  unfold send
  rw [dot_scaled,sq_sqrt (by norm_num),line_dot]
  ring

lemma move_raw (f : U → I → ℝ) :
    Move f (fun u => block (line (f u) 0)) (√2) := by
  intro x
  refine ⟨send x 0,?_,fun u => ?_⟩
  · rw [send_norm]
    simp [dot]
  rw [send_value]
  simp [dot]

lemma move_smoothed (σ : Equiv.Perm I) (f : U → I → ℝ) :
    Move (fun u => pre σ (f u)) (fun u => block (line (f u) (spring σ (f u)))) (√2) := by
  intro x
  refine ⟨send (head σ x) (spring σ (head σ x)),?_,fun u => ?_⟩
  · rw [send_norm,dot_self,dot_self,dot_self]
    exact Biloba.head_bound σ x
  rw [send_value]
  exact (Biloba.head_pair σ x (f u)).symm

end
end Linnik2.Balsam

end

/- BalsamWing -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue
open Biloba (spring head pre)

abbrev V (d : ℕ) := Fin d → ℝ

structure Wing (d : ℕ) where
  g : V d → V d
  side : V d → V d
  bound : ∀ u i, side u i ^ 2 ≤ 1
  move : Move g (fun u => block (line (safe u) (side u))) (√2)

namespace Wing
def raw (d : ℕ) : Wing d where
  g := safe
  side := fun _ => 0
  bound := by simp
  move := move_raw _

def smooth (σ : Equiv.Perm (Fin d)) : Wing d where
  g := fun u => pre σ (safe u)
  side := fun u => spring σ (safe u)
  bound := by
    intro u i
    unfold safe
    split
    · exact Biloba.spring_centre σ ‹_› i
    simp [spring]
  move := move_smoothed _ _

variable (F : Wing d)

def plane {X : V d → I → ℝ} {x : I → ℝ} (hx : dot x x ≤ 1)
    (hX : ∀ u v, dot (X u) (X v) =
      dot (block (line (safe u) (F.side u))) (block (line (safe v) (F.side v))) ^ k) :
    Plane k d where
  deck := {
    I := I
    x := x
    X := fun r => X r.2
    f := fun r => line (safe r.2) (F.side r.2)
    hx := hx
    hf := by
      intro u i j
      cases j with
      | false => exact F.bound u.2 i
      | true =>
        change safe u.2 i ^ 2 ≤ 1
        unfold safe
        split
        · exact centre_le ‹_› i
        norm_num
    shape := fun _ _ => hX _ _
  }
  left := by
    intro u hu i
    exact congrFun (ite_eq_left hu) i

def Represents (k : ℕ) (value : V d → ℝ) (A : Plane k d) :=
  ∀ {u}, valid u → (√2)^k * A.base u = value u ∧ A.side u = F.side u

end Wing

end
end Linnik2.Balsam

end

/- BalsamMoments -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue
open Biloba (spring head pre)

abbrev Q (d : ℕ) := Fin d × Fin d → ℝ
abbrev C (d : ℕ) := (Fin d × Fin d) × Fin d → ℝ

def quad (K : Q d) (f : V d) := dot K (prod f f)
def cube (K : C d) (f : V d) := dot K (prod (prod f f) f)

namespace Wing
variable (F : Wing d)
def image (u : V d) := block (line (safe u) (F.side u))

lemma square (K : Q d) (hK : (𝔼 i, K i ^ 2) ≤ 1) :
    ∃ A, F.Represents 2 (fun u => quad K (F.g u)) A := by
  obtain ⟨y,hy,hv⟩ := F.move.pair F.move K
  have hx := hy.trans ((dot_self K).trans_le hK)
  have h (u v : V d) : dot (prod (F.image u) (F.image u)) (prod (F.image v) (F.image v)) =
      dot (F.image u) (F.image v) ^ 2 := by rw [dot_prod,sq]
  refine ⟨F.plane (X:=fun u => prod (F.image u) (F.image u)) hx h,?_⟩
  intro u _
  constructor
  · rw [sq]
    exact hv u
  rfl

lemma cubic (K : C d) (hK : (𝔼 i, K i ^ 2) ≤ 1) :
    ∃ A, F.Represents 3 (fun u => cube K (F.g u)) A := by
  obtain ⟨y,hy,hv⟩ := (F.move.pair F.move).pair F.move K
  have hx := hy.trans ((dot_self K).trans_le hK)
  let X (u : V d) := prod (prod (F.image u) (F.image u)) (F.image u)
  have h (u v : V d) : dot (X u) (X v) = dot (F.image u) (F.image v) ^ 3 := by
    unfold X
    rw [dot_prod,dot_prod,pow_succ,sq]
  refine ⟨F.plane (X:=X) hx h,?_⟩
  intro u _
  constructor
  · rw [pow_succ,sq]
    exact hv u
  rfl

end Wing

end
end Linnik2.Balsam

end

/- BalsamConcrete -/
section
namespace Linnik2.Balsam
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J U : Type} [Fintype I] [Fintype J] {m n d : ℕ} {ε δ s t : ℝ}

variable {k : ℕ} {R : Type}
open Finch.Gannet.Canopy Finch.Gannet.Canopy.Mulberry
open Linnik2.Blue
open Biloba (spring head pre)

namespace Wing
variable (σ : Equiv.Perm (Fin d)) (H : Q d) (K : C d)

lemma raw_square (h : (𝔼 i, H i ^ 2) ≤ 1) :
    ∃ A, (raw d).Represents 2 (fun u => quad H (centre u)) A := by
  obtain ⟨A,hA⟩ := (raw d).square H h
  refine ⟨A,?_⟩
  intro u hu
  exact ⟨(hA hu).1.trans (by simp [raw,safe,hu]),(hA hu).2⟩

lemma raw_cube (h : (𝔼 i, K i ^ 2) ≤ 1) :
    ∃ A, (raw d).Represents 3 (fun u => cube K (centre u)) A := by
  obtain ⟨A,hA⟩ := (raw d).cubic K h
  refine ⟨A,?_⟩
  intro u hu
  exact ⟨(hA hu).1.trans (by simp [raw,safe,hu]),(hA hu).2⟩

lemma smoothed_square (h : (𝔼 i, Tamarack.pair σ H i ^ 2) ≤ 1) :
    ∃ A, (smooth σ).Represents 2 (fun u => quad H (centre u)) A := by
  obtain ⟨A,hA⟩ := (smooth σ).square (Tamarack.pair σ H) h
  refine ⟨A,?_⟩
  intro u hu
  refine ⟨(hA hu).1.trans ?_,(hA hu).2⟩
  have ht := Tamarack.two σ (pre σ (centre u)) (pre σ (centre u)) H
  rw [Biloba.pre_eq] at ht
  simp only [smooth,safe,ite_eq_left hu]
  exact ht.symm

lemma smoothed_cube (h : (𝔼 i, Tamarack.triple σ K i ^ 2) ≤ 1) :
    ∃ A, (smooth σ).Represents 3 (fun u => cube K (centre u)) A := by
  obtain ⟨A,hA⟩ := (smooth σ).cubic (Tamarack.triple σ K) h
  refine ⟨A,?_⟩
  intro u hu
  refine ⟨(hA hu).1.trans ?_,(hA hu).2⟩
  have ht := Tamarack.three σ (pre σ (centre u)) (pre σ (centre u)) (pre σ (centre u)) K
  rw [Biloba.pre_eq] at ht
  simp only [smooth,safe,ite_eq_left hu]
  exact ht.symm

lemma raw_extra {F : Plane k d} {value : V d → ℝ} (h : (raw d).Represents k value F)
    {u : V d} (hu : valid u) : F.extra u = 0 := by
  simp [Plane.extra,(h hu).2,raw]

lemma smooth_extra {F : Plane k d} {value : V d → ℝ} (h : (smooth σ).Represents k value F)
    {u : V d} (hu : valid u) : F.extra u = (3/4)*Tamarack.rough σ (centre u) := by
  rw [Plane.extra,(h hu).2]
  simp only [smooth,safe,ite_eq_left hu,Biloba.spring_sq]

end Wing

end
end Linnik2.Balsam

end

/- BanyanBoost -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Linnik2.Blue Linnik2.Briar Linnik2.Heron
variable {Q d n k : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {b : (ZMod Q)ˣ}
variable {K c m r s t x : ℝ} {u : Fin d → ℝ}
namespace Banyan

def boost (u : Fin d → ℝ) (m r : ℝ) (i : Fin d) := Pack.boost (u i) - (3*m/2-r)

def shape (u : Fin d → ℝ) (m r : ℝ) :=
  Briar.form (m^3 + (1-3*m+r)*r/2) (3*m^2+(1-3*m-r)/2) ((3*m-1)/2-r)
    (3*m-9/8) 1 (1/2)
    (Briar.displaced d m u) (fun i => u i ^ 2 - (m-r)) (boost u m r)

theorem covers (hu : valid u) (m r : ℝ) : CoversAll h u (shape u m r) := by
  intro b
  rw [shape,score_eq]
  apply invoice
  intro i j k l
  let y := gather d u i j k l
  refine (y.fourth (gather_valid d u hu.2 ..) m r).trans_eq ?_
  change _ = m^3+(1-3*m+r)*r/2 + (3*m^2+(1-3*m-r)/2)*(y.center m).one +
    ((3*m-1)/2-r)*(y.sq.center (m-r)).one + (3*m-9/8)*(y.center m).two +
    1*(y.center m).three + 1/2*(y.boosted.center (3*m/2-r)).two
  ring

end Banyan
end
end Linnik2.Finch.Gannet.Canopy

end

/- BanyanShape -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Linnik2.Blue Linnik2.Briar Linnik2.Heron
variable {Q d n k : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {b : (ZMod Q)ˣ}
variable {K c m r s t x : ℝ} {u : Fin d → ℝ}
namespace Banyan

open Limited
lemma half {a : ℝ} (ha : |x| ≤ a) : |x/2| ≤ a/2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right ha (by norm_num)

theorem small (hu : valid u) (hm : |m| ≤ 1) (hr : |r| ≤ 1) :
    Small 200 (shape u m r) := by
  have hf (i) : |Briar.displaced d m u i| ≤ 1+1 := minus (Limited.unit hu i) hm
  have hg (i) : |u i^2-(m-r)| ≤ 1+(1+1) := minus (pw (Limited.unit hu i) 2) (minus hm hr)
  have he (i) : |boost u m r i| ≤ (1+1/2)+(3*1/2+1) :=
    minus (plus (pw (Limited.unit hu i) 2) (half (Limited.unit hu i))) (minus (half (mul (pos 3) hm)) hr)
  constructor
  · intro i
    exact (plus (plus (pw hm 3) (half (mul
      (plus (minus (pos 1) (mul (pos 3) hm)) hr) hr)))
      (plus (mul (plus (mul (pos 3) (pw hm 2))
        (half (minus (minus (pos 1) (mul (pos 3) hm)) hr))) (hf i))
        (mul (minus (half (minus (mul (pos 3) hm) (pos 1))) hr) (hg i)))).trans (by norm_num)
  · intro i
    exact (plus (mul (minus (mul (pos 3) hm) (pos (9/8))) (mul (hf i.1) (hf i.2)))
      (mul (pos (1/2)) (mul (he i.1) (he i.2)))).trans (by norm_num)
  intro i
  exact (mul (pos 1) (mul (mul (hf i.1.1) (hf i.1.2)) (hf i.2))).trans (by norm_num)

end Banyan
end
end Linnik2.Finch.Gannet.Canopy

end

/- BanyanChoice -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Linnik2.Blue Linnik2.Briar Linnik2.Heron
variable {Q d n k : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {b : (ZMod Q)ˣ}
variable {K c m r s t x : ℝ} {u : Fin d → ℝ}
namespace Banyan
open Mulberry

variable (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

def read (L : Form d) := L.score h b (fullGrid d h)

def chosen (u : Fin d → ℝ) (x : ℝ) :=
  let m := plain d u
  let s := squared d u - m^2
  read h b (stencil4 u m s (m*x))

def best (u : Fin d → ℝ) :=
  let m := plain d u
  let V := squared d u
  min (Briar.mass d h b)
    (min (min (chosen h b u 0) (chosen h b u 0.16))
      (min (min (chosen h b u 0.33) (chosen h b u 0.5))
        (min (read h b (stencil3 u m))
          (min (read h b (stencilC u m)) (read h b (shape u m (m-V)))))))

lemma minFits {x y : ℝ} (he : Fits h b K u x) (hf : Fits h b K u y) :
    Fits h b K u (min x y) := by
  rcases min_choice x y with z|z
  · rw [z];exact he
  rw [z];exact hf

lemma moments (hu : valid u) :
    |plain d u| ≤ 1 ∧ |squared d u - plain d u ^ 2| ≤ 1 ∧ |plain d u - squared d u| ≤ 1 := by
  have : NeZero d := ⟨hu.1⟩
  have hv := mean_mem hu
  have hs : squared d u ≤ 1 :=
    expect_le univ_nonempty fun i _ => pow_le_one₀ (hu.2 i).1 (hu.2 i).2
  have hh : 0 ≤ squared d u := expect_nonneg fun _ _ => sq_nonneg _
  exact ⟨(abs_of_nonneg hv.1).trans_le hv.2,abs_le.mpr
    ⟨by linarith only [hh,pow_le_one₀ hv.1 hv.2 (n:=2)],by linarith only [hs,sq_nonneg (plain d u)]⟩,
    abs_le.mpr ⟨by linarith only [hv.1,hs],by linarith only [hv.2,hh]⟩⟩

lemma choice (hu : valid u) (hx : |x| ≤ 1) : Fits h b 200 u (chosen h b u x) := by
  obtain ⟨hm,hs,_⟩ := moments hu
  exact Or.inr ⟨_,covers_active hu (.inl ⟨_,_,_,rfl⟩),
    Limited.small4 hu hm hs ((Limited.mul hm hx).trans (by norm_num)),le_rfl⟩

theorem best_fits (hu : valid u) : Fits h b 200 u (best h b u) := by
  obtain ⟨hm,_,hr⟩ := moments hu
  unfold best
  refine minFits h b (.inl le_rfl) (minFits h b (minFits h b ?_ ?_)
    (minFits h b (minFits h b ?_ ?_) (minFits h b ?_ (minFits h b ?_ ?_))))
  · exact choice h b hu (by norm_num)
  · exact choice h b hu (by norm_num)
  · exact choice h b hu (by norm_num)
  · exact choice h b hu (by norm_num)
  · exact .inr ⟨_,covers_active hu (.inr (.inl ⟨_,rfl⟩)),Limited.small3 hu hm,le_rfl⟩
  · exact .inr ⟨_,covers_active hu (.inr (.inr ⟨_,rfl⟩)),Limited.smallC hu hm,le_rfl⟩
  exact .inr ⟨_,covers hu _ _,small hu hm hr,le_rfl⟩

end Banyan
end
end Linnik2.Finch.Gannet.Canopy

end

/- BanyanContract -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Linnik2.Blue Linnik2.Briar Linnik2.Heron
variable {Q d n k : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {b : (ZMod Q)ˣ}
variable {K c m r s t x : ℝ} {u : Fin d → ℝ}
namespace Banyan
open Mulberry
open BalsamPlan
open Linnik2.Balsam (Plane Session)
open Pine (Law)

structure OfferAt (d : ℕ) where
  rho : Law
  tax : Law
  sigma : Law
  field : Input
  width : ℕ → ℝ
  gauge : Gauge
  second : Plane 2 d
  smooth : Plane 2 d
  raw : Plane 3 d
  filtered : Plane 3 d
  p : ℝ
  β : ℝ
  γ : ℝ
  pos : 0 < p
  slope : 0 ≤ β
  floor : 0 ≤ γ

namespace OfferAt
variable (F : OfferAt d) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

def D (u : Fin d → ℝ) := best h b u - F.β * trimmed F.tax d u - F.γ
def z (u : Fin d → ℝ) := selected F.rho d u
def quote := F.p * 2.2043 + F.β * 1.27101 + F.γ * 4.09754

def MayPair (u v : Fin d → ℝ) :=
  (¬menuTests F.sigma F.field F.width F.gauge 0.00000009 u v) ∧
    Session F.gauge F.second F.smooth F.raw F.filtered 0.0000000001 u v

structure Good : Prop where
  cap : ∀ u, fair u → F.D h b u ≤ F.p
  duo : ∀ u v, fair u → fair v → F.MayPair u v →
    F.D h b u ≤ F.z u * F.p ∨ F.D h b v ≤ 0 ∨
      F.D h b u*F.z v + (1-F.z u)*F.D h b v ≤ F.z v * F.p

def billet (H : F.Good h b) : Billet d where
  rho := F.rho
  tax := F.tax
  sigma := F.sigma
  field := F.field
  width := F.width
  gauge := F.gauge
  second := F.second
  smooth := F.smooth
  raw := F.raw
  filtered := F.filtered
  amount := F.p
  slope := F.β
  flat := F.γ
  net := fun u => F.D h b u / F.p
  pos := F.pos.le
  rate := F.slope
  floor := F.floor
  cap := fun u hu => (div_le_one F.pos).mpr (H.cap u hu)
  pair := by
    intro u v hu hv h₁ h₂ h₃ h₄
    by_contra h₀
    rcases H.duo u v hu hv ⟨h₀,h₄⟩ with h|h|h
    · exact ((lt_div_iff₀ F.pos).mp h₁).not_ge h
    · exact h₂.not_ge (div_nonpos_of_nonpos_of_nonneg h F.pos.le)
    apply h₃.not_ge
    rw [div_mul_eq_mul_div,mul_div_assoc',←add_div]
    exact (div_le_iff₀ F.pos).mpr h

lemma works (H : F.Good h b) : (F.billet h b H).Works h b 200 F.quote := by
  refine ⟨le_rfl,?_⟩
  intro u hu
  refine Fits.more (best_fits h b hu.1) ?_
  change _ ≤ F.p * (F.D h b u / F.p) + F.β * trimmed F.tax d u + F.γ
  rw [mul_div_cancel₀ _ F.pos.ne',D]
  linarith

end OfferAt

end Banyan
end
end Linnik2.Finch.Gannet.Canopy

end

/- BanyanPlan -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Linnik2.Blue Linnik2.Briar Linnik2.Heron
variable {Q d n k : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {b : (ZMod Q)ˣ}
variable {K c m r s t x : ℝ} {u : Fin d → ℝ}
namespace Banyan
open Mulberry
open BalsamPlan
open Linnik2.Balsam (Plane Session)
open Pine (Law)

open Filter Weave
variable {A : ℝ}

def Plan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : Accounts,
    ∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤ A * (𝔼 b, Briar.mass q.factorial (M.co q) b) + ε ∧
      ∀ b, ∃ F : OfferAt q.factorial, F.Good (M.co q) b ∧ F.quote ≤ M.price q b

theorem Plan.bill (h : Plan A) : BilletPlan A := by
  intro ε hε
  obtain ⟨M,ht⟩ := h ε hε
  refine ⟨M,200,by norm_num,?_⟩
  filter_upwards [ht] with q hq
  refine ⟨hq.1,?_⟩
  intro b
  obtain ⟨F,hF,hq⟩ := hq.2 b
  exact ⟨F.billet _ _ hF,hq,(F.works _ _ hF).2⟩

theorem Plan.frozen (h : Plan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := h.bill.frozen ha hA

end Banyan
end
end Linnik2.Finch.Gannet.Canopy

end

/- LarchTable -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

abbrev RealMat := D → D → ℝ
abbrev RealCube := D → D → D → ℝ

lemma gram_psd (R : Mat) (ι : I → D) (f : I → ℝ) :
    0 ≤ 𝔼 i, 𝔼 j, (gram R (ι i) (ι j) : ℝ)*f i*f j := by
  simp only [gram,Int.cast_sum,Int.cast_mul,sum_mul,expect_sum_comm]
  apply sum_nonneg
  intro k _
  have he (i j : I) : (R (ι i) k : ℝ)*R (ι j) k*f i*f j =
      (R (ι i) k*f i)*(R (ι j) k*f j) := by ring
  simp only [he,←mul_expect,←expect_mul,←sq]
  exact sq_nonneg _

end
end Linnik2.Larch

end

/- LarchPSDRows -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def weigh (ι : I → D) (A : RealMat) (f : I → ℝ) :=
  𝔼 i, 𝔼 j, A (ι i) (ι j)*f i*f j

lemma point (t x y : ℝ) : 2*(t*x*y) ≤ |t| *x^2+|t| *y^2 := by
  rcases le_total t 0 with h|h
  · rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x+y))]
  rw [abs_of_nonneg h]
  linarith only [mul_nonneg h (sq_nonneg (x-y))]

variable [Nonempty I]

lemma row_bound (hc : Clock σ ι) (A : RealMat) (f : I → ℝ)
    (h₁ : ∀ i, (𝔼 j, |A i j|) ≤ t) (h₂ : ∀ j, (𝔼 i, |A i j|) ≤ t) :
    weigh ι A f ≤ t * (𝔼 i, f i ^ 2) := by
  have h := expect_le_expect (s:=univ) fun i _ =>
    expect_le_expect (s:=univ) fun j _ => point (A (ι i) (ι j)) (f i) (f j)
  simp only [expect_add_distrib,←mul_expect] at h
  rw [expect_comm (f:=fun i j => |A (ι i) (ι j)| *(f j)^2)] at h
  have cut (K : RealMat) (hk : ∀ i, (𝔼 j, |K i j|) ≤ t) :
      (𝔼 i, 𝔼 j, |K (ι i) (ι j)| *f i^2) ≤ t*(𝔼 i, f i^2) := by
    rw [mul_expect]
    refine expect_le_expect fun i _ => ?_
    rw [←expect_mul,hc.mean (fun j => |K (ι i) j|)]
    exact mul_le_mul_of_nonneg_right (hk (ι i)) (sq_nonneg _)
  unfold weigh
  linarith only [h,cut A h₁,cut (fun i j => A j i) h₂]

end
end Linnik2.Larch

end

/- LarchPSDLimit -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

variable {p q w : ℤ} {A R : Mat}

def norm (A : Mat) (w : ℤ) : RealMat := fun i j => A i j / (w:ℝ)

lemma translate (f : D → ℤ) (h : (∑ j, |f j|)*q ≤ 12*p*w*10^12)
    (hq : 0 < q) : (𝔼 j, |(f j:ℝ)|) ≤ (p:ℝ)/q*w*10^12 := by
  have hg : (∑ j, |(f j:ℝ)|)*(q:ℝ) ≤ 12*p*w*10^12 := by exact_mod_cast h
  have : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [Fintype.expect_eq_sum_div_card]
  simp only [D,Fintype.card_fin,Nat.cast_ofNat]
  field_simp
  linarith only [hg]

lemma padded (A R : Mat) (hw : 0 < w) (ι : I → D) (f : I → ℝ) :
    (10:ℝ)^12*w*weigh ι (norm A w) f ≤ weigh ι (norm (pad A R w) 1) f := by
  have h : weigh ι (norm (pad A R w) 1) f =
      (10:ℝ)^12*w*weigh ι (norm A w) f +
      (w:ℝ)*(𝔼 i, 𝔼 j, (gram R (ι i) (ι j) : ℝ)*f i*f j) := by
    simp only [weigh,norm,pad,Int.cast_one,div_one,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,mul_expect,←expect_add_distrib]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    have : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hw.le) (gram_psd R ι f))

lemma limit [Nonempty I] (hc : Clock σ ι) (h : Test A R w p q) (hw : 0 < w) (hq : 0 < q)
    (f : I → ℝ) :
    weigh ι (norm A w) f ≤ (p:ℝ)/q * (𝔼 i, f i^2) := by
  have : 0 < (w:ℝ) := by exact_mod_cast hw
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^12*w by positivity)
  refine (padded A R hw ι f).trans ?_
  rw [show (10:ℝ)^12*w*((p:ℝ)/q*(𝔼 i, f i^2)) =
    (p:ℝ)/q*w*10^12*(𝔼 i, f i^2) by ring]
  apply row_bound hc <;> intro i <;> simp only [norm,Int.cast_one,div_one]
  · exact translate _ (h.1 i) hq
  exact translate _ (h.2 i) hq

end
end Linnik2.Larch

end

/- LarchPSDGram -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def cNorm (A : Cube) (w : ℤ) : RealCube := fun i j k => A i j k / (w:ℝ)

def matOf (A : RealCube) : RealMat := fun i j => 𝔼 s, 𝔼 t, A i s t * A j s t

lemma mat_cNorm (A : Cube) (w : ℤ) :
    matOf (cNorm A w) = norm (square A) (w^2*144) := by
  funext i j
  simp only [matOf,norm,cNorm,square,Int.cast_mul,Int.cast_sum,Int.cast_pow,Int.cast_ofNat,
    Fintype.expect_eq_sum_div_card,D,Fintype.card_fin,Nat.cast_ofNat,div_mul_div_comm,
    ←sum_div]
  rw [div_div,div_div]
  ring_nf

def slice (ι : I → D) (A : RealCube) (f : I → ℝ) (j k : I) :=
  𝔼 i, A (ι i) (ι j) (ι k) * f i

def energy (ι : I → D) (A : RealCube) (f : I → ℝ) :=
  𝔼 j, 𝔼 k, (slice ι A f j k)^2

lemma energy_eq [Nonempty I] (hc : Clock σ ι) (A : RealCube) (f : I → ℝ) :
    energy ι A f = weigh ι (matOf A) f := by
  have he (i l : D) : matOf A i l = 𝔼 j, 𝔼 k, A i (ι j) (ι k)*A l (ι j) (ι k) := by
    symm
    refine Eq.trans (b:=𝔼 j, 𝔼 k, A i (ι j) k*A l (ι j) k)
      (expect_congr rfl fun j _ => hc.mean (fun k => A i (ι j) k*A l (ι j) k)) ?_
    exact hc.mean (fun j => 𝔼 k, A i j k * A l j k)
  simp only [energy,slice,weigh,he,sq,expect_mul,mul_expect]
  have swap (F : I → I → I → I → ℝ) :
      (𝔼 j, 𝔼 k, 𝔼 i, 𝔼 l, F j k i l) = 𝔼 i, 𝔼 l, 𝔼 j, 𝔼 k, F j k i l := by
    have aux (g : I → I → I → ℝ) :
        (𝔼 j, 𝔼 k, 𝔼 i, g j k i) = 𝔼 i, 𝔼 j, 𝔼 k, g j k i := by
      conv_rhs => rw [expect_comm]
      exact expect_congr rfl fun j _ => expect_comm _ _ (g j)
    rw [aux (fun j k i => 𝔼 l, F j k i l)]
    exact expect_congr rfl fun i _ => aux (fun j k l => F j k i l)
  rw [swap]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  ring

end
end Linnik2.Larch

end

/- LarchPSDCube -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def toll (ι : I → D) (A : RealCube) (f : I → ℝ) :=
  𝔼 i, 𝔼 j, 𝔼 k, A (ι i) (ι j) (ι k)*f i*f j*f k

lemma toll_eq (ι : I → D) (A : RealCube) (f : I → ℝ) :
    toll ι A f = 𝔼 j, 𝔼 k, slice ι A f j k * (f j * f k) := by
  rw [toll,expect_comm]
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  simp only [slice,expect_mul,mul_assoc]

lemma toll_sq (ι : I → D) (A : RealCube) (f : I → ℝ) :
    toll ι A f ^ 2 ≤ energy ι A f * (𝔼 i, f i^2)^2 := by
  have h := expect_mul_sq_le_sq_mul_sq univ
    (fun p : I × I => slice ι A f p.1 p.2) (fun p => f p.1*f p.2)
  rw [←univ_product_univ,expect_product,expect_product,expect_product] at h
  simp only [mul_pow,←mul_expect,←expect_mul] at h
  rw [toll_eq,energy,sq (𝔼 i, f i^2)]
  simpa only [←mul_expect,←expect_mul] using h

lemma space [Nonempty I] (hc : Clock σ ι) {A : Cube} {R : Mat} {w p q : ℤ}
    (ht : Test (square A) R (w^2*144) (p^2) (q^2))
    (hw : 0 < w) (hp : 0 ≤ p) (hq : 0 < q) (f : I → ℝ) :
    |toll ι (cNorm A w) f| ≤ (p:ℝ)/q * (𝔼 i, f i^2) * √(𝔼 i, f i^2) := by
  have h₁ : 0 ≤ (𝔼 i, f i^2) := expect_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt h₁]
  refine (toll_sq ..).trans ?_
  rw [energy_eq hc,mat_cNorm]
  have ht' := limit hc ht (by positivity) (by positivity) f
  push_cast at ht'
  exact (mul_le_mul_of_nonneg_right ht' (sq_nonneg _)).trans_eq (by rw [mul_pow,div_pow];ring)

end
end Linnik2.Larch

end

/- LarchPSDGrad -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def step (σ : Equiv.Perm I) (f : I → ℝ) := fun i => f i - f (σ i)
def delta (g : D → ℝ) := fun i => g i - g (pre i)

lemma parts (hc : Clock σ ι) (F : D → ℝ) (f : I → ℝ) :
    (𝔼 i, delta F (ι i)*f i) = 𝔼 i, F (ι i)*step σ f i := by
  simp only [delta,step,sub_mul,mul_sub,expect_sub_distrib]
  congr 1
  symm
  exact Fintype.expect_equiv σ _ _ fun i => by simp only [hc.next,pre,add_sub_cancel_right]

def delta2 (A : RealMat) : RealMat := fun i j =>
  delta (fun s => delta (A s) j) i

def delta3 (A : RealCube) : RealCube := fun i j k =>
  delta (fun s => delta2 (A s) j k) i

lemma by_two (hc : Clock σ ι) (A : RealMat) (f : I → ℝ) :
    weigh ι (delta2 A) f = weigh ι A (step σ f) := by
  unfold weigh delta2
  have hw (i j : I) (x : ℝ) : x*f i*f j = x*f j*f i := by ring
  conv_lhs =>
    enter [2,i,2,j]
    rw [hw i j]
  simp only [←expect_mul]
  have hd (i : D) :
      (𝔼 j, delta (fun s => delta (A s) (ι j)) i * f j) =
      delta (fun s => 𝔼 j, A s (ι j) * step σ f j) i := by
    simpa only [delta,sub_mul,expect_sub_distrib] using congrArg₂ (· - ·) (parts hc (A i) f) (parts hc (A (pre i)) f)
  simp_rw [hd]
  rw [parts hc]
  apply expect_congr rfl
  intro i _
  rw [expect_mul]
  exact expect_congr rfl fun j _ => by ring

end
end Linnik2.Larch

end

/- LarchPSDThree -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

lemma toll_outer (ι : I → D) (A : RealCube) (f : I → ℝ) :
    toll ι A f = 𝔼 i, weigh ι (A (ι i)) f * f i := by
  unfold toll weigh
  simp only [expect_mul]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ => ?_
  ring

lemma by_three (hc : Clock σ ι) (A : RealCube) (f : I → ℝ) :
    toll ι (delta3 A) f = toll ι A (step σ f) := by
  have hh (i : D) : weigh ι (delta3 A i) f =
      delta (fun j => weigh ι (A j) (step σ f)) i := by
    change _ = weigh ι (A i) (step σ f) - weigh ι (A (pre i)) (step σ f)
    rw [←by_two hc,←by_two hc (A (pre i))]
    simp only [weigh,delta3,delta,sub_mul,expect_sub_distrib]
  simp only [toll_outer,hh]
  exact parts hc _ _

lemma drop2 (ι : I → D) (h : RealMat) (x : D → ℝ) (hu : (𝔼 i, u i) = 0) :
    weigh ι (fun i j => h i j + x i + x j) u = weigh ι h u := by
  have h' (i j : I) : (h (ι i) (ι j)+x (ι i)+x (ι j))*u i*u j =
      h (ι i) (ι j)*u i*u j + x (ι i)*u i*u j + x (ι j)*u j*u i := by ring
  simp only [weigh,h',expect_add_distrib,←mul_expect,←expect_mul,hu,mul_zero,add_zero]

lemma drop3 (ι : I → D) (h : RealCube) (x : RealMat) (hu : (𝔼 i, u i) = 0) :
    toll ι (fun i j k => h i j k+x i j+x i k+x j k) u = toll ι h u := by
  have he (i : D) :
      weigh ι (fun j k => h i j k+x i j+x i k+x j k) u =
        weigh ι (h i) u + weigh ι x u := by
    rw [←drop2 ι (h i) (x i) hu]
    simp only [weigh,add_mul,expect_add_distrib]
  simp only [toll_outer,he,add_mul,expect_add_distrib,←mul_expect,hu,mul_zero,add_zero]

end
end Linnik2.Larch

end

/- LarchDigits -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchBin -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchTri -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchRate -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchSlope -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchArea -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchBend -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchSpace -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchSpeed -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section

end
end Linnik2.Larch

end

/- LarchPSDLink -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def base2 (r : Bool) : RealMat := fun i j => 144*(H r i j:ℝ)/4410
def base3 (r : Bool) : RealCube := fun i j k => 1728*(T r i j k:ℝ)/6615

lemma low_map (r : Bool) (ι : I → D) (hu : (𝔼 i, u i) = 0) :
    weigh ι (base2 r) u = weigh ι (norm (hh r) 4410) u := by
  rw [←drop2 ι (base2 r) (fun i => (offset r i:ℝ)/4410) hu]
  have he : norm (hh r) 4410 = fun i j => base2 r i j + (offset r i:ℝ)/4410 +
      (offset r j:ℝ)/4410 := by
    funext i j
    rw [norm,certBin,base2]
    push_cast;ring
  rw [he]

lemma high_map (r : Bool) (ι : I → D) (hu : (𝔼 i, u i) = 0) :
    toll ι (base3 r) u = toll ι (cNorm (tt r) 6615) u := by
  rw [←drop3 ι (base3 r) (fun i j => (fixer r i j:ℝ)/6615) hu]
  have he : cNorm (tt r) 6615 = fun i j k => base3 r i j k + (fixer r i j:ℝ)/6615 +
      (fixer r i k:ℝ)/6615 + (fixer r j k:ℝ)/6615 := by
    funext i j k
    rw [cNorm,certTri,base3]
    push_cast;ring
  rw [he]

lemma low_diff (r : Bool) :
    norm (hh r) 4410 = delta2 (norm (gg r) (4410*144)) := by
  funext i j
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (certRate r i j)
  simp only [diff2,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [norm,delta2,delta,Int.cast_ofNat,Int.cast_mul]
  linarith only [hz]

lemma high_diff (r : Bool) :
    cNorm (tt r) 6615 = delta3 (cNorm (kk r) (6615*1728)) := by
  funext i j k
  have hz := congrArg (fun z : ℤ => (z:ℝ)) (certSlope r i j k)
  simp only [diff3,diff2,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hz
  simp only [cNorm,delta3,delta2,delta,Int.cast_ofNat,Int.cast_mul]
  linarith only [hz]

end
end Linnik2.Larch

end

/- LarchPSDFinal -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

variable [Nonempty I]

def var (u : I → ℝ) := 𝔼 i, u i^2

lemma sharp_two (r : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    weigh ι (base2 r) u ≤
      min (0.15*var u) (0.0682*var (step σ u)) := by
  rw [low_map r ι hu]
  apply le_min
  · convert limit hc (certArea r) (by norm_num) (by norm_num) u using 1
    norm_num [var]
  rw [low_diff,by_two hc]
  convert limit hc (certBend r) (by norm_num) (by norm_num) (step σ u) using 1
  norm_num [var]

lemma sharp_three (r : Bool) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    |toll ι (base3 r) u| ≤ min (0.396*var u*√(var u))
      (0.315*var (step σ u)*√(var (step σ u))) := by
  rw [high_map r ι hu]
  apply le_min
  · convert space hc (certSpace r) (by norm_num) (by norm_num) (by norm_num) u using 1
    norm_num [var]
  rw [high_diff,by_three hc]
  convert space hc (certSpeed r) (by norm_num) (by norm_num) (by norm_num) (step σ u) using 1
  norm_num [var]

end
end Linnik2.Larch

end

/- LarchPSDClass -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

def baseB (z : R105) : RealMat := fun i j => 144 *
  (∑ k, ∑ l, ((four z i j k l:ℝ)+four z k l i j+2*four z i k j l+2*four z j k i l))/4410
def baseC (z : R105) : RealCube := fun i j k => 1728 *
  (∑ l, ((four z i j k l:ℝ)+four z j k i l+four z k i j l+
    four z k l i j+four z i l j k+four z j l k i))/6615

lemma see2 (r : Bool) : baseB (start r) = base2 r := by
  funext i j
  simp only [baseB,base2,H,lifted,Int.cast_mul,Int.cast_sum,Int.cast_add,
    Int.cast_natCast,Int.cast_ofNat]

lemma see3 (r : Bool) : baseC (start r) = base3 r := by
  funext i j k
  simp only [baseC,base3,T,lifted,Int.cast_sum,Int.cast_add,Int.cast_natCast]

lemma shiftB (z : R105) (r i j : D) :
    baseB (mul r*z) (i+r) (j+r) = baseB z i j := by
  unfold baseB
  refine congrArg (fun x : ℝ => 144*x/4410) ?_
  symm
  cases hf : flip r
  · refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k => ?_
    refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
    simp only [Equiv.coe_addRight,turn,hf,Bool.false_eq_true,↓reduceIte]
  conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
  simp only [Equiv.coe_addRight,turn,hf,↓reduceIte]
  have hs (i j k l : D) : four z i j k l = four z i j l k :=
    congrArg (yes z) (by abel)
  have ht (i j k l : D) : four z i j k l = four z j i k l :=
    congrArg (yes z) (by abel)
  rw [hs i j k l,ht k l i j]
  ring

lemma shiftC (z : R105) (r i j k : D) :
    baseC (mul r*z) (i+r) (j+r) (k+r) = baseC z i j k := by
  unfold baseC
  refine congrArg (fun x : ℝ => 1728*x/6615) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
  simp only [Equiv.coe_addRight,turn]
  split <;> ring

end
end Linnik2.Larch

end

/- LarchPSDAll -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}

variable [Nonempty I] {z : R105}

theorem legal (hz : Legal z) (hc : Clock σ ι) (hu : (𝔼 i, u i) = 0) :
    weigh ι (baseB z) u ≤ min (0.15*var u) (0.0682*Tamarack.rough σ u) ∧
    |toll ι (baseC z) u| ≤ min (0.396*var u*√(var u))
      (0.315*Tamarack.rough σ u*√(Tamarack.rough σ u)) := by
  obtain ⟨r,t,h⟩ := orbits z hz.1 hz.2.1 hz.2.2
  have hb (i j : D) : baseB z i j = base2 r (i-t) (j-t) := by
    rw [h,←see2,←shiftB _ t (i-t) (j-t),sub_add_cancel,sub_add_cancel]
  have ht (i j k : D) : baseC z i j k = base3 r (i-t) (j-t) (k-t) := by
    rw [h,←see3,←shiftC _ t (i-t) (j-t) (k-t),sub_add_cancel,sub_add_cancel,sub_add_cancel]
  simp only [weigh,toll,hb,ht]
  exact ⟨sharp_two r (hc.shift t) hu,sharp_three r (hc.shift t) hu⟩

end
end Linnik2.Larch

end

/- LarchFormOne -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

variable (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma port_eq (i j k l : Fin n) : port n h b i j k l = window b i j k l := by
  rw [Briar.port_formula,window,Caper.disp,Caper.disp,←add_sub_assoc,←add_sub_assoc,←add_assoc]

lemma mass_eq : gain * mass n h b = total n b := by
  simp only [mass,value,total,avg4,port_eq,Pi.one_apply,one_mul]

lemma first_eq (hf : (𝔼 i, f i) = 0) :
    gain * (4*p1 n h b (fullGrid n h) f) = 𝔼 i, firstMarginal b i * f i := by
  rw [←Briar.first_mean]
  have ht : 4*value n h b (fun i j k l => (gather n f i j k l).one) =
      Caper.charge f (window b) := by
    simp only [value,gather,Heron.Pack.one,port_eq,Caper.charge,avg4,mul_expect]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
    ring
  rw [ht,Caper.charge_window]
  simp only [firstMarginal,sub_mul,expect_sub_distrib,←mul_expect,mul_assoc,hf,
    mul_zero,sub_zero,mul_comm (f _)]

end
end Linnik2.Larch

end

/- LarchFormGrid -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

abbrev Grid4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def corner2 (W : Grid4 n) (i j k l : Fin n) :=
  W i j k l + W k l i j + 2*W i k j l + 2*W j k i l

def turn3 (W : Grid4 n) (i j k l : Fin n) := W i j k l + W k l i j
def corner3 (W : Grid4 n) (i j k l : Fin n) :=
  turn3 W i j k l + turn3 W j k i l + turn3 W k i j l

def second (W : Grid4 n) (i j : Fin n) := gain * (𝔼 k, 𝔼 l, corner2 W i j k l)
def third (W : Grid4 n) (i j k : Fin n) := gain * ((2/3)*(𝔼 l, corner3 W i j k l))

def bin (W : Grid4 n) (f : Fin n → ℝ) :=
  𝔼 i, 𝔼 j, second W i j * f i * f j

def tri (W : Grid4 n) (f : Fin n → ℝ) :=
  𝔼 i, 𝔼 j, 𝔼 k, third W i j k * f i * f j * f k

lemma turn (F : Grid4 n) :
    avg4 (fun i j k l => F j k i l) = avg4 F := by
  unfold avg4
  rw [expect_comm]
  apply expect_congr rfl
  intro j _
  rw [expect_comm]

lemma turn' (F : Grid4 n) :
    avg4 (fun i j k l => F k i j l) = avg4 F :=
  (turn (fun i j k l => F j k i l)).trans (turn F)

lemma swap23 (F : Grid4 n) :
    avg4 (fun i j k l => F i k j l) = avg4 F := by
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

end
end Linnik2.Larch

end

/- LarchFormQuad -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

lemma bin_eq (W : Grid4 n) (f : Fin n → ℝ) :
    bin W f = gain * (avg4 (fun i j k l => f i * f j * W i j k l) +
      avg4 (fun i j k l => f k * f l * W i j k l) +
      4 * avg4 (fun i j k l => f i * f k * W i j k l)) := by
  have a := Caper.reflect_avg (fun i j k l => f k*f l*W i j k l)
  have b := swap23 (fun i j k l => f i*f k*W i j k l)
  have x := (turn (fun i j k l => f i*f k*W i j k l))
  have y : avg4 (fun i j k l => f i*f j*W j k i l) =
      avg4 (fun i j k l => f i*f k*W i j k l) := by
    rw [←x]
    simp only [mul_comm (f _) (f _)]
  have e : bin W f = gain * (avg4 (fun i j k l => f i*f j*corner2 W i j k l)) := by
    simp only [bin,avg4,second,mul_expect,expect_mul]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
    ring
  rw [e]
  refine congrArg (gain * ·) ?_
  simp only [avg4,corner2,mul_add,mul_left_comm (_*_) (2:ℝ),expect_add_distrib,←mul_expect] at *
  linarith only [a,b,y]

variable (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma second_eq (f : Fin n → ℝ) :
    gain * (6*p2 n h b (fullGrid n h) f) = bin (window b) f := by
  rw [←Briar.second_mean]
  simp only [gather,Heron.Pack.two,Briar.value_div,Briar.value_add]
  rw [Briar.value_left n h b (fun i _ _ l => f i*f l),
    Briar.value_left n h b (fun i _ k _ => f i*f k),
    Briar.value_right n h b (fun i _ k _ => f i*f k)]
  rw [bin_eq]
  simp only [value,port_eq,avg4]
  ring

end
end Linnik2.Larch

end

/- LarchFormTri -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

lemma tri_eq (W : Grid4 n) (f : Fin n → ℝ) :
    tri W f = gain * (2*avg4 (fun i j k l => f i*f j*f k*W i j k l)
      + 2*avg4 (fun i j k l => f i*f k*f l*W i j k l)) := by
  let P := fun i j k l => f i*f j*f k*turn3 W i j k l
  have e : tri W f = gain * ((2/3)*(avg4 P + avg4 (fun i j k l => P j k i l) +
      avg4 (fun i j k l => P k i j l))) := by
    simp only [tri,avg4,third,corner3,P,mul_expect,expect_mul,←expect_add_distrib]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
    ring
  rw [e,turn P,turn' P]
  have ht : avg4 P = avg4 (fun i j k l => f i*f j*f k*W i j k l) +
      avg4 (fun i j k l => f i*f k*f l*W i j k l) := by
    rw [←Caper.reflect_avg (fun i j k l => f i*f k*f l*W i j k l)]
    simp only [P,avg4,turn3,←expect_add_distrib]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
    ring
  rw [ht]
  ring

variable (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
lemma third_eq (f : Fin n → ℝ) :
    gain * (4*p3 n h b (fullGrid n h) f) = tri (window b) f := by
  rw [←Briar.third_mean]
  simp only [gather,Heron.Pack.three,Briar.value_div,Briar.value_add]
  rw [Briar.value_left n h b (fun i _ k l => f i*f k*f l),
    Briar.value_right n h b (fun i j k _ => f i*f j*f k)]
  rw [tri_eq]
  simp only [value,port_eq,avg4]
  ring

end
end Linnik2.Larch

end

/- LarchFormCell -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

open Caper (clockKey cell window35)
variable [NeZero n] (hn : 12 ∣ n) (b : (ZMod 35)ˣ)
include hn
lemma second35 (i j : Fin n) :
    second (window b) i j = baseB (clockKey b.val) (time 12 i) (time 12 j) := by
  let z := clockKey b.val
  let s := time 12 i
  let t := time 12 j
  let F (k l : D) := (four z s t k l : ℝ)+four z k l s t+2*four z s k t l+2*four z t k s l
  have hc (k l : Fin n) :
      corner2 (window b) i j k l = 105/24 * F (time 12 k) (time 12 l) := by
    simp only [corner2,window35,cell,F,s,t,z]
    ring
  have he (k) := Cinnamon.time_mean hn (F k)
  simp only [second,hc,←mul_expect,he]
  rw [Cinnamon.time_mean hn (fun k => 𝔼 l, F k l)]
  simp only [baseB,F,z,s,t,gain,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    Nat.cast_ofNat,←sum_div]
  ring

lemma third35 (i j k : Fin n) :
    third (window b) i j k = baseC (clockKey b.val) (time 12 i) (time 12 j) (time 12 k) := by
  let z := clockKey b.val
  let s := time 12 i
  let t := time 12 j
  let w := time 12 k
  let F (l : D) := (four z s t w l:ℝ)+four z t w s l+four z w s t l+
      four z w l s t+four z s l t w+four z t l w s
  have hc (l : Fin n) :
      corner3 (window b) i j k l = 105/24 * F (time 12 l) := by
    simp only [corner3,turn3,window35,cell,F,s,t,w,z]
    ring
  simp only [third,hc,←mul_expect]
  rw [Cinnamon.time_mean hn F]
  simp only [baseC,F,z,s,t,w,gain,expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

end
end Linnik2.Larch

end

/- LarchFormBound -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}

variable [NeZero n]
def tick (n : ℕ) [NeZero n] := Equiv.addRight (1 : Fin n)
lemma clock (hn : 12 ∣ n) : Clock (tick n) (time 12) := by
  refine ⟨fun i => ?_⟩
  change time 12 (i+1) = _
  ext
  change (i.val+ (1:Fin n).val) % n % 12 = (i.val % 12+1) % 12
  have hv : (1:Fin n).val = 1 % n := rfl
  rw [hv,Nat.mod_mod_of_dvd _ hn,←Nat.add_mod_mod,Nat.mod_mod_of_dvd _ hn,Nat.mod_add_mod]

theorem low (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hf : (𝔼 i, f i) = 0) :
    bin (window b) f ≤ min (0.15*var f) (0.0682*Tamarack.rough (tick n) f) ∧
    |tri (window b) f| ≤ min (0.396*var f*√(var f))
      (0.315*Tamarack.rough (tick n) f*√(Tamarack.rough (tick n) f)) := by
  simp only [bin,tri,second35 hn,third35 hn]
  exact legal (Caper.valid35 b) (clock hn) hf

end
end Linnik2.Larch

end

/- LarchFormOrth -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Balsam (prod dot cube quad)
variable {J : Type} [Fintype J]

def mute (v : I → ℝ) := fun i => v i - 𝔼 j, v j

def keep (P : (I → ℝ) → I → ℝ) (u : I → ℝ) :=
  ∀ w, dot (P w) u = dot w u

lemma keep_mute (hu : (𝔼 i, u i) = 0) : keep mute u := by
  intro w
  simp only [dot,mute,sub_mul,expect_sub_distrib,←mul_expect,hu,mul_zero,sub_zero]

def together (P : (I → ℝ) → I → ℝ) (Q : (J → ℝ) → J → ℝ)
    (w : I × J → ℝ) (p : I × J) :=
  P (fun i => Q (fun j => w (i,j)) p.2) p.1

lemma keep.pair {P : (I → ℝ) → I → ℝ} {Q : (J → ℝ) → J → ℝ}
    {v : J → ℝ} (h : keep P u) (g : keep Q v) :
    keep (together P Q) (prod u v) := by
  intro w
  unfold dot prod together
  rw [←univ_product_univ,expect_product,expect_product]
  let F (i : I) := Q (fun j => w (i,j))
  refine Eq.trans (b:=𝔼 i, 𝔼 j, F i j*(u i*v j)) ?_ ?_
  · rw [expect_comm]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun j _ => ?_
    simp only [←mul_assoc,←expect_mul]
    exact congrArg (· * v j) (h (fun i => F i j))
  refine expect_congr rfl fun i _ => ?_
  simp only [mul_left_comm _ (u i),←mul_expect]
  exact congrArg (u i * ·) (g (fun j => w (i,j)))

end
end Linnik2.Larch

end

/- LarchFormRest -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Balsam (prod dot cube quad)
variable {J : Type} [Fintype J]

variable (W L : Grid4 n)
def remB : Balsam.Q n := together mute mute
  (fun p => second W p.1 p.2 - second L p.1 p.2)
def remC : Balsam.C n := together (together mute mute) mute
  (fun p => third W p.1.1 p.1.2 p.2 - third L p.1.1 p.1.2 p.2)
variable (hf : (𝔼 i, f i) = 0)
include hf

lemma remB_eq :
    quad (remB W L) f = bin W f - bin L f := by
  rw [quad,remB,((keep_mute hf).pair (keep_mute hf)) _]
  unfold dot prod
  rw [←univ_product_univ,expect_product]
  simp only [bin,sub_mul,←mul_assoc,expect_sub_distrib]

lemma remC_eq :
    cube (remC W L) f = tri W f - tri L f := by
  rw [cube,remC,(((keep_mute hf).pair (keep_mute hf)).pair (keep_mute hf)) _]
  unfold dot prod
  rw [←univ_product_univ,expect_product,←univ_product_univ,expect_product]
  simp only [tri,sub_mul,←mul_assoc,expect_sub_distrib]

end
end Linnik2.Larch

end

/- LarchFormScore -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

def tilt (b : (ZMod Q)ˣ) (f : Fin n → ℝ) :=
  𝔼 i, firstMarginal b i * f i

omit [NeZero n] in
lemma read_eq (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (f g e : Fin n → ℝ)
    (hf : (𝔼 i, f i) = 0) (hg : (𝔼 i, g i) = 0) :
    gain * Banyan.read h b (form a₀ a₁ a₂ a₃ a₄ a₅ f g e) =
    a₀ * total n b + a₁ / 4 * tilt b f + a₂ / 4 * tilt b g +
    a₃ / 6 * bin (window b) f + a₄ / 4 * tri (window b) f + a₅ / 6 * bin (window b) e := by
  rw [Banyan.read,Briar.score_eq,Briar.schedule,tilt,tilt,←mass_eq h,←first_eq h b hf,←first_eq h b hg,
    ←second_eq h,←second_eq h,←third_eq h]
  ring

lemma first_shift (u : Fin n → ℝ) (m : ℝ) :
    tilt b (fun i => u i-m) = tilt b u := by
  simp only [tilt,mul_sub,expect_sub_distrib,←expect_mul,Caper.first_zero,zero_mul,sub_zero]

lemma mass_zero (u : Fin n → ℝ) :
    (𝔼 i, displaced n (plain n u) u i) = 0 := by
  simp only [displaced,plain,expect_sub_distrib,expect_const univ_nonempty,sub_self]

end
end Linnik2.Larch

end

/- LarchFormPrice -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ)

def fourPay (D m V y w B C L x : ℝ) :=
  let s := V-m^2
  D*(m^4+s^2+2*x^2*s) + (m^3-x^3-(m-x)*(s+x^2))*y +
    (s+x^2)/2*w + (m^2-x^2)*B + (m-x)*C + L/6

def threePay (D m y B C : ℝ) :=
  D*m^3+3*m^2/4*y+m/2*B+C/4

def extraPay (D m y B C : ℝ) :=
  D*(m-3*m^2+3*m^3)+(1-3*m)^2/4*y+(9*m-3)/6*B+3/4*C

def plusPay (D m V y w B C L : ℝ) :=
  let r := m-V
  D*(m^3+(1-3*m+r)*r/2)+ (3*m^2+(1-3*m-r)/2)/4*y+ ((3*m-1)/2-r)/4*w +
    (3*m-9/8)/6*B+C/4+L/12

def sqv (u : Fin n → ℝ) := fun i => u i ^ 2
def bend (u : Fin n → ℝ) (x : ℝ) :=
  residual n (plain n u - x) (squared n u - plain n u ^ 2 + x^2) u
def rise (u : Fin n → ℝ) := boost u (plain n u) (plain n u - squared n u)

lemma fact1 :
    tilt b (displaced n (plain n u) u) = tilt b u :=
  first_shift b u _

lemma fact2 :
    tilt b (fun i => u i ^ 2 - squared n u) = tilt b (sqv u) :=
  first_shift b (sqv u) _

lemma fact3 : (𝔼 i, (u i ^ 2 - squared n u)) = 0 := by
  simp only [squared,expect_sub_distrib,expect_const univ_nonempty,sub_self]

omit [NeZero n] in
lemma fact4 : (𝔼 i : Fin n, (0 : Fin n → ℝ) i) = 0 := by simp

end
end Linnik2.Larch

end

/- LarchFormValue -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ)

lemma read4 (x : ℝ) :
    gain * Banyan.read h b (stencil4 u (plain n u) (squared n u - plain n u ^ 2) x) =
      fourPay (total n b) (plain n u) (squared n u) (tilt b u) (tilt b (sqv u))
      (bin (window b) (centre u)) (tri (window b) (centre u)) (bin (window b) (bend u x)) x := by
  have hv : residual n 0 (squared n u - plain n u ^ 2 + plain n u ^ 2) u =
      fun i => u i^2 - squared n u := by simp [Briar.residual,funext_iff]
  rw [stencil4,hv,read_eq _ _ _ _ _ _ _ _ _ _ _ (mass_zero u) (fact3 u),fact1,fact2]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,fourPay,bend,Petal.constant,Petal.entry]
  ring

lemma read3 :
    gain * Banyan.read h b (stencil3 u (plain n u)) =
      threePay (total n b) (plain n u) (tilt b u)
      (bin (window b) (centre u)) (tri (window b) (centre u)) := by
  rw [stencil3,read_eq _ _ _ _ _ _ _ _ _ _ _ (mass_zero u) fact4,fact1]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,threePay]
  ring

end
end Linnik2.Larch

end

/- LarchFormMore -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ)

lemma readC :
    gain * Banyan.read h b (stencilC u (plain n u)) =
      extraPay (total n b) (plain n u) (tilt b u)
      (bin (window b) (centre u)) (tri (window b) (centre u)) := by
  rw [stencilC,read_eq _ _ _ _ _ _ _ _ _ _ _ (mass_zero u) fact4,fact1]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,extraPay]
  ring
lemma readB :
    gain * Banyan.read h b (shape u (plain n u) (plain n u - squared n u)) =
      plusPay (total n b) (plain n u) (squared n u) (tilt b u) (tilt b (sqv u))
      (bin (window b) (centre u)) (tri (window b) (centre u)) (bin (window b) (rise u)) := by
  rw [shape,sub_sub_cancel,read_eq _ _ _ _ _ _ _ _ _ _ _ (mass_zero u) (fact3 u),fact1,fact2]
  have hc : displaced n (plain n u) u = centre u := rfl
  rw [hc,plusPay,rise]
  ring

end
end Linnik2.Larch

end

/- LarchFormPick -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ)

def pick (D m V y w B C : ℝ) (L : ℝ → ℝ) (T : ℝ) :=
  let F := fun t => fourPay D m V y w B C (L (m*t)) (m*t)
  min D (min (min (F 0) (F 0.16)) (min (min (F 0.33) (F 0.5))
    (min (threePay D m y B C) (min (extraPay D m y B C) (plusPay D m V y w B C T)))))

lemma gain_pos : 0 < gain := by norm_num [gain]

theorem best_eq :
    gain * best h b u =
      pick (total n b) (plain n u) (squared n u) (tilt b u) (tilt b (sqv u))
      (bin (window b) (centre u)) (tri (window b) (centre u))
      (fun x => bin (window b) (bend u x)) (bin (window b) (rise u)) := by
  simp only [best,chosen,mul_min_of_nonneg _ _ gain_pos.le,mass_eq,read3,readC,readB,read4,pick]

end
end Linnik2.Larch

end

/- LarchFormSize -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n]
variable {u : Fin n → ℝ} {p t x S J T m V : ℝ}

structure Caps (f : Fin n → ℝ) (S J : ℝ) : Prop where
  zero : (𝔼 i, f i) = 0
  norm : var f ≤ S
  rough : Tamarack.rough (tick n) f ≤ J

def cut (u : Fin n → ℝ) (p : ℝ) :=
  fun i => Mint.form p (plain n u) (squared n u) (u i)

lemma caps (hu : valid u) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (he : α - β = 1+2*t-2*p) (hp : p ≤ T) (hq : 2-p ≤ T)
    (hJ : Tamarack.rough (tick n) u ≤ J) :
    Caps (cut u p) (span p t α β (plain n u) (squared n u)) (T^2*J) := by
  constructor
  · simp only [cut,Mint.form,plain,squared,expect_sub_distrib,←mul_expect,
      expect_const univ_nonempty,sub_self]
  · exact Mint.variance hu.2 rfl rfl ha hb he
  have hd := expect_le_expect (s:=univ) fun i _ =>
    drift (m:=plain n u) (V:=squared n u) (hu.2 i) (hu.2 (tick n i)) hp hq
  rw [←mul_expect] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hJ (sq_nonneg _))

lemma basic_caps (u : Fin n → ℝ) (hJ : Tamarack.rough (tick n) u ≤ J) :
    Caps (centre u) (squared n u - plain n u ^ 2) J := by
  refine ⟨mass_zero u,(Mulberry.centre_eq u).le,?_⟩
  simpa only [Tamarack.rough,centre,sub_sub_sub_cancel_right] using hJ

end
end Linnik2.Larch

end

/- LarchFormBend -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n]
variable {u : Fin n → ℝ} {p t x S J T m V : ℝ}

def bendVar (m V t : ℝ) :=
  (1-2*t)^2*V+(2*t-1/2)^2*(m-V)-(V-2*t*m)^2

def bendLip (t : ℝ) := 2*max (1-t) t

omit [NeZero n] in
lemma bend_cut (u : Fin n → ℝ) (x : ℝ) :
    bend u x = cut u (2*(plain n u - x)) := by
  funext i
  simp only [bend,Briar.residual,cut,Mint.form]
  ring

lemma bend_span (t m V : ℝ) :
    span (2*t) (2*t-1/2) 0 0 m V = bendVar m V t := by
  unfold span bendVar
  ring

theorem bend_caps (hu : valid u) (x : ℝ) (hJ : Tamarack.rough (tick n) u ≤ J) :
    Caps (bend u x) (bendVar (plain n u) (squared n u) (plain n u - x))
      ((bendLip (plain n u - x))^2*J) := by
  rw [bend_cut,←bend_span]
  refine caps hu le_rfl le_rfl (by ring) ?_ ?_ hJ
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  rw [show 2-2*(plain n u-x) = 2*(1-(plain n u-x)) by ring]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

end
end Linnik2.Larch

end

/- LarchFormRise -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n]
variable {u : Fin n → ℝ} {p t x S J T m V : ℝ}

def riseVar (m V : ℝ) :=
  let t := (m-V)/(1-m)
  (9/4)*V - t^2*(1-m)*(2+t) - (V+m/2)^2

omit [NeZero n] in
lemma rise_cut (u : Fin n → ℝ) : rise u = cut u (-1/2) := by
  funext i
  simp only [rise,Banyan.boost,Pack.boost,cut,Mint.form]
  ring

lemma rise_span (hm : m < 1) :
    let t := (m-V)/(1-m)
    span (-1/2) t (2+2*t) 0 m V = riseVar m V := by
  let t := (m-V)/(1-m)
  have h : t*(1-m) = m-V := div_mul_cancel₀ _ (sub_pos.mpr hm).ne'
  unfold span riseVar
  dsimp only
  unfold t at h
  linear_combination ((m-V)/(1-m))*(3*((m-V)/(1-m))+4) * h

theorem rise_caps (hu : valid u) (hm : plain n u < 1) (hJ : Tamarack.rough (tick n) u ≤ J) :
    Caps (rise u) (riseVar (plain n u) (squared n u)) ((5/2)^2*J) := by
  have hv : squared n u ≤ plain n u :=
    expect_le_expect fun i _ => sq_le (hu.2 i).1 (hu.2 i).2
  have ht := div_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hm.le)
  rw [rise_cut,←rise_span hm]
  exact caps hu (by positivity) le_rfl (by ring) (by norm_num) (by norm_num) hJ

end
end Linnik2.Larch

end

/- LarchFormCaps -/
section
namespace Linnik2.Larch
open Finset Real Mint
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] {σ : Equiv.Perm I} {ι : I → Fin 12}
variable {a b c d t : ℝ} {u v : I → ℝ}
open Cinnamon (avg4 time)
open Caper (gain total window firstMarginal)
open Briar (mass value port gather fullGrid p1 p2 p3)
variable {Q n : ℕ} [NeZero Q] {f : Fin n → ℝ}
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Briar (form displaced residual stencil4 stencil3 stencilC)
open Mulberry (centre)
open Banyan (best chosen shape boost)
open Heron
variable [NeZero n]
variable {u : Fin n → ℝ} {p t x S J T m V : ℝ}

def b0 (S J : ℝ) := min (0.15*S) (0.0682*J)
def c0 (S J : ℝ) := min (0.396*S*√S) (0.315*J*√J)

lemma Caps.nn (h : Caps f S J) : 0 ≤ S ∧ 0 ≤ J :=
  ⟨(expect_nonneg fun _ _ => sq_nonneg _).trans h.norm,
   (expect_nonneg fun _ _ => sq_nonneg _).trans h.rough⟩

lemma inc3 {e a b : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (h : a ≤ b) :
    e*a*√a ≤ e*b*√b :=
  mul_le_mul (mul_le_mul_of_nonneg_left h he) (Real.sqrt_le_sqrt h)
    (sqrt_nonneg _) (mul_nonneg he (ha.trans h))

lemma Caps.base (h : Caps f S J) (hn : 12 ∣ n) (b : (ZMod 35)ˣ) :
    bin (window b) f ≤ b0 S J ∧ |tri (window b) f| ≤ c0 S J := by
  obtain ⟨hs,ht⟩ := low hn b h.zero
  have hv : 0 ≤ var f := expect_nonneg fun _ _ => sq_nonneg _
  have hj : 0 ≤ Tamarack.rough (tick n) f := expect_nonneg fun _ _ => sq_nonneg _
  exact ⟨hs.trans (min_le_min
      (mul_le_mul_of_nonneg_left h.norm (by norm_num))
      (mul_le_mul_of_nonneg_left h.rough (by norm_num))),
    ht.trans (min_le_min (inc3 (by norm_num) hv h.norm) (inc3 (by norm_num) hj h.rough))⟩

end
end Linnik2.Larch

end

/- RedwoodRange -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}

lemma pair_up (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    2*(a*b) ≤ a+b ∧ a+b-a*b ≤ 1 := by
  constructor
  · exact by linarith only [mul_le_of_le_one_right ha.1 hb.2,mul_le_of_le_one_left hb.1 ha.2]
  linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]

lemma first_pair (hx : x.Valid) : x.two ≤ x.one ∧ 2*x.one-x.two ≤ 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  simp only [Pack.two,Pack.one]
  constructor <;> linarith only [pair_up ha hb,pair_up ha hc,pair_up ha hd,
    pair_up hb hc,pair_up hb hd,pair_up hc hd]

lemma triple_up (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) :
    3*(a*b*c) ≤ a*b+a*c+b*c := by
  linarith only [mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) hc.2,
    mul_le_of_le_one_right (mul_nonneg ha.1 hc.1) hb.2,
    mul_le_of_le_one_right (mul_nonneg hb.1 hc.1) ha.2]

lemma third_pair (hx : x.Valid) : x.three ≤ x.two := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  simp only [Pack.three,Pack.two]
  linarith only [triple_up ha hb hc,triple_up ha hb hd,triple_up ha hc hd,triple_up hb hc hd]

lemma first_le (hx : x.Valid) : x.one ≤ 1 := by
  linarith only [first_pair hx]

lemma four_nn (hx : x.Valid) : 0 ≤ x.four :=
  mul_nonneg (mul_nonneg (mul_nonneg hx.1.1 hx.2.1.1) hx.2.2.1.1) hx.2.2.2.1

end
end Linnik2.Redwood

end

/- RedwoodSquare -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}

def chord (t a : ℝ) := t^2+(1-2*t)*a
def box (x : Pack) (t : ℝ) := Pack.mk (chord t x.a) (chord t x.b) (chord t x.c) (chord t x.d)

lemma chord_le (ha : a ∈ Set.Icc (0:ℝ) 1) (t : ℝ) : (a-t)^2 ≤ chord t a := by
  unfold chord
  linarith only [sq_le ha.1 ha.2]

lemma chord_pair (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    (a-t)^2*(b-t)^2 ≤ chord t a * chord t b :=
  mul_le_mul (chord_le ha t) (chord_le hb t) (sq_nonneg _) ((sq_nonneg _).trans (chord_le ha t))

lemma upper2 (hx : x.Valid) (t : ℝ) :
    (x.center t).sq.two ≤ (box x t).two := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  simp only [Pack.two,Pack.sq,Pack.center,box]
  linarith only [chord_pair ha hb t,chord_pair ha hc t,chord_pair ha hd t,
    chord_pair hb hc t,chord_pair hb hd t,chord_pair hc hd t]

def top4 (x : Pack) (t : ℝ) := x.four - (x.center t).four + (x.center t).sq.two

lemma interpolate (x : Pack) (t : ℝ) :
    x.four - (x.center t).four + (box x t).two =
    x.two + 2*t^2*(x.one-x.two) - 4*t*(x.two-x.three) := by
  simp only [Pack.four,Pack.center,box,Pack.two,Pack.one,Pack.three,chord]
  ring

end
end Linnik2.Redwood

end

/- RedwoodPoly -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}

def topC (x : Pack) := x.one-3*x.two+3*x.three

theorem top4_mem (hx : x.Valid) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    top4 x t ∈ Set.Icc (0:ℝ) 1 := by
  unfold top4
  constructor
  · linarith only [four_nn hx,Pack.quadratic (x.center t)]
  refine (add_le_add_right (upper2 hx t) _).trans ?_
  rw [interpolate]
  have h := mul_le_of_le_one_left (sub_nonneg.mpr (first_pair hx).1) (pow_le_one₀ ht.1 ht.2 (n:=2))
  linarith only [h,mul_nonneg ht.1 (sub_nonneg.mpr (third_pair hx)),(first_pair hx).2]

theorem topC_mem (hx : x.Valid) : topC x ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨(four_nn hx).trans (Pack.complement x hx),by
    unfold topC
    linarith only [first_le hx,third_pair hx]⟩

theorem top3_mem (hx : x.Valid) : x.three ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(four_nn hx).trans (Pack.three_to_four x hx),
    (third_pair hx).trans ((first_pair hx).1.trans (first_le hx))⟩

end
end Linnik2.Redwood

end

/- RedwoodSharp -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}

lemma leaf_max (h : a ∈ Set.Icc (0:ℝ) 1) :
    a*(1-a) ∈ Set.Icc (0:ℝ) 1 ∧ a*(1-a) ≤ 1-a := by
  have ht := mul_le_of_le_one_left (sub_nonneg.mpr h.2) h.2
  exact ⟨⟨mul_nonneg h.1 (sub_nonneg.mpr h.2),ht.trans (sub_le_self _ h.1)⟩,ht⟩

lemma leaf_le (hx : x.Valid) : x.leaf.Valid ∧ x.leaf.one ≤ 1-x.one := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  refine ⟨⟨(leaf_max ha).1,(leaf_max hb).1,(leaf_max hc).1,(leaf_max hd).1⟩,?_⟩
  simp only [Pack.one,Pack.leaf]
  linarith only [(leaf_max ha).2,(leaf_max hb).2,(leaf_max hc).2,(leaf_max hd).2]

lemma cross_nn {y : Pack} (hx : x.Valid) (hy : y.Valid) : 0 ≤ x.cross y := by
  obtain ⟨⟨a₁,_⟩,⟨b₁,_⟩,⟨c₁,_⟩,d₁,_⟩ := hx
  obtain ⟨⟨a₂,_⟩,⟨b₂,_⟩,⟨c₂,_⟩,d₂,_⟩ := hy
  rw [Pack.cross,show (x.a+x.b+x.c+x.d)*(y.a+y.b+y.c+y.d)-
    (x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d) =
    x.a*(y.b+y.c+y.d)+x.b*(y.a+y.c+y.d)+x.c*(y.a+y.b+y.d)+x.d*(y.a+y.b+y.c) by ring]
  positivity

theorem sharp_mem (hx : x.Valid) : x.sharp ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(four_nn hx).trans (x.product_sharp hx),?_⟩
  obtain ⟨hv,he⟩ := leaf_le hx
  rw [Pack.sharp]
  linarith only [he,third_pair hx,(first_pair hx).1,(first_pair hv).1,cross_nn hx hv]

end
end Linnik2.Redwood

end

/- RedwoodSlot -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather value mass fullGrid score_eq Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

def slice (u : Fin n → ℝ) (F : Pack → ℝ) : Point n :=
  fun i j k l => F (gather n u i j k l)

def cost (W : Point n) (A : Point n) :=
  avg4 fun i j k l => A i j k l * W i j k l

def recipe (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (f g e : Fin n → ℝ) : Point n :=
  fun i j k l => a₀ + a₁*(gather n f i j k l).one + a₂*(gather n g i j k l).one +
    a₃*(gather n f i j k l).two + a₄*(gather n f i j k l).three + a₅*(gather n e i j k l).two

lemma cost_eq (A : Point n) : cost (Caper.window b) A = value n h b A := by
  simp only [value,Larch.port_eq,cost,avg4]

lemma evaluate (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (f g e : Fin n → ℝ) :
    Banyan.read h b (Briar.form a₀ a₁ a₂ a₃ a₄ a₅ f g e) =
    cost (Caper.window b) (recipe a₀ a₁ a₂ a₃ a₄ a₅ f g e) := by
  rw [Banyan.read,score_eq,cost_eq h]
  unfold recipe
  simp only [Briar.value_add,Briar.value_const,Briar.value_scale,Briar.first_mean,
    Briar.second_mean,Briar.third_mean,Briar.schedule]

end
end Linnik2.Redwood

end

/- RedwoodPicks -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather value mass fullGrid score_eq Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

lemma three_use : Banyan.read h b (Briar.stencil3 u m) =
    cost (Caper.window b) (slice u Pack.three) := by
  rw [Briar.stencil3,evaluate]
  congr 1
  funext i j k l
  simp only [recipe,slice,gather,Briar.displaced,Pack.one,Pack.two,Pack.three]
  ring

lemma other_use : Banyan.read h b (Briar.stencilC u m) =
    cost (Caper.window b) (slice u topC) := by
  rw [Briar.stencilC,evaluate]
  congr 1
  funext i j k l
  simp only [recipe,slice,gather,Briar.displaced,topC,Pack.one,Pack.two,Pack.three]
  ring

lemma sharp_use : Banyan.read h b (Banyan.shape u m r) =
    cost (Caper.window b) (slice u Pack.sharp) := by
  rw [Banyan.shape,evaluate]
  congr 1
  funext i j k l
  rw [slice,Pack.centered_sharp _ m r]
  simp only [recipe,gather,Briar.displaced,Banyan.boost,Pack.one,Pack.two,Pack.three,
    Pack.leaf,Pack.center,Pack.boosted]
  ring

end
end Linnik2.Redwood

end

/- RedwoodFourth -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather value mass fullGrid score_eq Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

lemma fourth_formula (x : Pack) :
    Petal.constant m s z + 4*Petal.entry m s z*(x.center m).one +
      2*(s+z^2)*(x.sq.center (s+m^2)).one + 6*(m^2-z^2)*(x.center m).two +
      4*(m-z)*(x.center m).three + 1*((x.center (m-z)).sq.center (s+z^2)).two =
      top4 x (m-z) := by
  unfold top4
  rw [x.expand_four (m-z)]
  simp only [Petal.constant,Petal.entry,Pack.one,Pack.two,Pack.three,Pack.center,Pack.sq]
  ring

lemma four_use : Banyan.read h b (Briar.stencil4 u m s z) =
    cost (Caper.window b) (slice u (fun x => top4 x (m-z))) := by
  rw [Briar.stencil4,evaluate]
  congr 1
  funext i j k l
  rw [slice,←fourth_formula m s z]
  simp only [recipe,gather,Briar.displaced,Briar.residual,Pack.center,Pack.sq,sub_zero]

lemma base_use :
    mass n h b = cost (Caper.window b) (1 : Point n) := by
  rw [cost_eq h,mass]

end
end Linnik2.Redwood

end

/- RedwoodMenu -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather value mass fullGrid score_eq Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

def item (W : Point n) (u : Fin n → ℝ) (t : ℝ) :=
  cost W (slice u (fun x => top4 x (plain n u - plain n u*t)))

def menu (W : Point n) (u : Fin n → ℝ) :=
  min (cost W 1)
    (min (min (item W u 0) (item W u 0.16))
      (min (min (item W u 0.33) (item W u 0.5))
        (min (cost W (slice u Pack.three))
          (min (cost W (slice u topC)) (cost W (slice u Pack.sharp))))))

theorem menu_eq :
    Banyan.best h b u = menu (Caper.window b) u := by
  simp only [Banyan.best,Banyan.chosen,menu,item,base_use,three_use,other_use,sharp_use,four_use]

def compareCost (W L : Point n) (e : ℝ) :=
  ∀ A : Point n, (∀ i j k l, A i j k l ∈ Set.Icc (0:ℝ) 1) →
    cost W A ≤ cost L A + e

lemma min_step {a b c d e : ℝ} (h : a ≤ c+e) (g : b ≤ d+e) :
    min a b ≤ min c d + e := by
  rw [←min_add_add_right]
  exact min_le_min h g

end
end Linnik2.Redwood

end

/- RedwoodTransport -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather value mass fullGrid score_eq Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

variable {W L : Point n} {e : ℝ} {u : Fin n → ℝ}

theorem compareCost.transfer (hc : compareCost W L e) (hu : valid u) :
    menu W u ≤ menu L u + e := by
  have hi := Briar.gather_valid n u hu.2
  have hj (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      item W u t ≤ item L u t + e := by
    obtain ⟨ha,hb⟩ := Mulberry.mean_mem hu
    have hs : plain n u-plain n u*t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (mul_le_of_le_one_right ha ht.2),
        (sub_le_self _ (mul_nonneg ha ht.1)).trans hb⟩
    exact hc _ (fun i j k l => top4_mem (hi i j k l) hs)
  refine min_step (hc _ ?_) (min_step (min_step (hj _ ?_) (hj _ ?_))
    (min_step (min_step (hj _ ?_) (hj _ ?_))
      (min_step (hc _ (fun i j k l => top3_mem (hi i j k l)))
        (min_step (hc _ (fun i j k l => topC_mem (hi i j k l)))
          (hc _ (fun i j k l => sharp_mem (hi i j k l)))))))
  all_goals norm_num [Set.mem_Icc]

end
end Linnik2.Redwood

end

/- RedwoodBid -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Briar (Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Banyan (OfferAt)
open Linnik2.Finch.Gannet.Canopy.BalsamPlan
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (F : OfferAt n) (Y : (Fin n → ℝ) → ℝ)

def net (u : Fin n → ℝ) := Y u - F.β*trimmed F.tax n u - F.γ

structure Ready : Prop where
  cap : ∀ u, fair u → net F Y u ≤ F.p
  duo : ∀ u v, fair u → fair v → F.MayPair u v →
    net F Y u ≤ F.z u * F.p ∨ net F Y v ≤ 0 ∨
      net F Y u*F.z v+(1-F.z u)*net F Y v ≤ F.z v*F.p

def bid (H : Ready F Y) {e : ℝ} (he : 0 ≤ e) : Billet n where
  rho := F.rho
  tax := F.tax
  sigma := F.sigma
  field := F.field
  width := F.width
  gauge := F.gauge
  second := F.second
  smooth := F.smooth
  raw := F.raw
  filtered := F.filtered
  amount := F.p
  slope := F.β
  flat := F.γ + e
  net := fun u => net F Y u / F.p
  pos := F.pos.le
  rate := F.slope
  floor := add_nonneg F.floor he
  cap := fun u hu => (div_le_one F.pos).mpr (H.cap u hu)
  pair := by
    intro u v hu hv h₁ h₂ h₃ h₄
    by_contra h₀
    rcases H.duo u v hu hv ⟨h₀,h₄⟩ with h|h|h
    · exact ((lt_div_iff₀ F.pos).mp h₁).not_ge h
    · exact h₂.not_ge (div_nonpos_of_nonpos_of_nonneg h F.pos.le)
    apply h₃.not_ge
    rw [div_mul_eq_mul_div,mul_div_assoc',←add_div]
    exact (div_le_iff₀ F.pos).mpr h

end
end Linnik2.Redwood

end

/- RedwoodInvoice -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Briar (Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Banyan (OfferAt)
open Linnik2.Finch.Gannet.Canopy.BalsamPlan
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (F : OfferAt n) (Y : (Fin n → ℝ) → ℝ)

theorem invoice (H : Ready F Y) {L : Point n} {e z : ℝ} (he : 0 ≤ e)
    (hc : compareCost (Caper.window b) L e)
    (hy : ∀ u, fair u → menu L u ≤ Y u) (hz : F.quote+4.09754*e ≤ z) :
    (bid F Y H he).Works h b 200 z := by
  constructor
  · change F.p*2.2043 + F.β*1.27101 + (F.γ+e)*4.09754 ≤ z
    unfold Banyan.OfferAt.quote at hz
    linarith only [hz]
  intro u hu
  refine Fits.more (Banyan.best_fits h b hu.1) ?_
  change _ ≤ F.p * (net F Y u/F.p) + F.β * trimmed F.tax n u + (F.γ+e)
  rw [mul_div_cancel₀ _ F.pos.ne',net,menu_eq]
  linarith only [hc.transfer hu.1,hy u hu]

def Charge (b : (ZMod Q)ˣ) (n : ℕ) (z : ℝ) :=
  ∃ (F : OfferAt n) (Y : (Fin n → ℝ) → ℝ) (L : Point n) (e : ℝ),
    Ready F Y ∧ 0 ≤ e ∧ compareCost (Caper.window b) L e ∧
    (∀ u, fair u → menu L u ≤ Y u) ∧ F.quote+4.09754*e ≤ z

end
end Linnik2.Redwood

end

/- RedwoodPlan -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Briar (Point)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Banyan (OfferAt)
open Linnik2.Finch.Gannet.Canopy.BalsamPlan
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (F : OfferAt n) (Y : (Fin n → ℝ) → ℝ)

open Filter Weave
variable {A : ℝ}

def Plan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : Accounts,
    ∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤ A * (𝔼 b, Briar.mass q.factorial (M.co q) b) + ε ∧
      ∀ b, Charge b q.factorial (M.price q b)

theorem Plan.bill (h : Plan A) : BilletPlan A := by
  intro ε hε
  obtain ⟨M,ht⟩ := h ε hε
  refine ⟨M,200,by norm_num,?_⟩
  filter_upwards [ht] with q hq
  refine ⟨hq.1,?_⟩
  intro b
  obtain ⟨F,Y,L,e,hF,he,hc,hy,hz⟩ := hq.2 b
  exact ⟨_,invoice (M.co q) b F Y hF he hc hy hz⟩

theorem Plan.frozen (h : Plan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := h.bill.frozen ha hA

end
end Linnik2.Redwood

end

/- RedwoodShift -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Briar (Point)
open Cinnamon (avg4)
abbrev Actions (w : Plot) (n : ℕ) := Fin n → Fin n → Fin n → Fin n → Keys w
variable (k : Point n) (d : Actions w n)

def layer (F : Keys w → ℝ) : Point n :=
  fun i j p q => k i j p q * F (d i j p q)

def charge (t : w.Space) := avg4 (layer w k d (loss w t))

lemma charge_nn (hk : ∀ i j p q, 0 ≤ k i j p q) (t : w.Space) : 0 ≤ charge w k d t :=
  expect_nonneg fun i _ => expect_nonneg fun j _ => expect_nonneg fun p _ =>
    expect_nonneg fun q _ => mul_nonneg (hk i j p q) (loss_nn ..)

theorem cover (hk : ∀ i j p q, 0 ≤ k i j p q) (t : w.Space) :
    compareCost (layer w k d (natural w t)) (layer w k d (diluted w t)) (charge w k d t) := by
  intro A ha
  simp only [cost,charge,avg4,←expect_add_distrib]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => expect_le_expect fun p _ =>
    expect_le_expect fun q _ => ?_
  have h := mul_le_mul_of_nonneg_left (survive w t (d i j p q) (ha i j p q)) (hk i j p q)
  unfold layer
  linarith only [h]

end
end Linnik2.Redwood

end

/- RedwoodMean -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Briar (Point)
open Cinnamon (avg4)
variable (k : Point n) (d : Actions w n)

lemma exchange (F : I → Point n) :
    (𝔼 t, avg4 (F t)) = avg4 (fun i j k l => 𝔼 t, F t i j k l) := by
  unfold avg4
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun k _ => ?_
  rw [expect_comm]

theorem charge_mean :
    (𝔼 t, charge w k d t) =
    (𝔼 t, avg4 (layer w k d (natural w t))) - center w * avg4 k := by
  unfold charge
  rw [exchange,exchange (fun t => layer w k d (natural w t))]
  simp only [avg4,layer,←mul_expect,average_loss,natural_mean,mul_sub,
    expect_sub_distrib,←expect_mul,mul_comm (center w)]

theorem layer_mean :
    (𝔼 t, avg4 (layer w k d (diluted w t))) = avg4 k := by
  rw [exchange (fun t => layer w k d (diluted w t))]
  simp only [layer,←mul_expect,diluted_one,mul_one]

end
end Linnik2.Redwood

end

/- RedwoodCRT -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin.Alias (baseWeight)

def modulus := ∏ p : w.primes, p.val

instance : NeZero (modulus w) :=
  ⟨(prod_pos fun p _ => (w.prop _ p.property).pos).ne'⟩

lemma independent : Pairwise (fun p q : w.primes => p.val.Coprime q.val) := by
  intro p q h
  exact (Nat.coprime_primes (w.prop _ p.property) (w.prop _ q.property)).mpr
    (fun he => h (Subtype.ext he))

def split : ZMod (modulus w) ≃+* Keys w :=
  ZMod.prodEquivPi (fun p : w.primes => p.val) (independent w)

def units : (ZMod (modulus w))ˣ ≃* w.Space :=
  (Units.mapEquiv (split w).toMulEquiv).trans MulEquiv.piUnits

lemma units_val (b : (ZMod (modulus w))ˣ) (p : w.primes) :
    (units w b p).val = split w b.val p := rfl

lemma totient :
    (modulus w).totient = ∏ p : w.primes, p.val.totient := by
  have h := Fintype.card_congr (units w).toEquiv
  simp only [Plot.Space,Fintype.card_pi,ZMod.card_units_eq_totient] at h
  exact h

end
end Linnik2.Redwood

end

/- RedwoodFactor -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin.Alias (baseWeight)

lemma local_weight (hp : p.Prime) (x : ZMod p) : baseWeight p x = simple p x := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [baseWeight,simple,isUnit_iff_ne_zero,Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  split_ifs <;> tauto

lemma product (a : Keys w) :
    (if IsUnit a then (modulus w:ℝ) / ((modulus w).totient:ℝ) else 0) =
      ∏ p : w.primes, baseWeight p.val (a p) := by
  rw [totient]
  simp only [Pi.isUnit_iff,modulus,Nat.cast_prod]
  split
  next h => simp only [baseWeight,h,ite_true,prod_div_distrib]
  next h =>
    push Not at h
    obtain ⟨p,hp⟩ := h
    exact (prod_eq_zero (mem_univ p) (by simp [baseWeight,hp])).symm

lemma split_weight (x : ZMod (modulus w)) :
    baseWeight (modulus w) x = ∏ p : w.primes, simple p.val (split w x p) := by
  refine Eq.trans (b:=∏ p : w.primes, baseWeight p.val (split w x p)) ?_ ?_
  · rw [←product]
    simp only [isUnit_map_iff,baseWeight]
  exact prod_congr rfl fun p _ => local_weight (w.prop _ p.property) _

theorem natural_eq (b : (ZMod (modulus w))ˣ) (a : ZMod (modulus w)) :
    baseWeight (modulus w) (b.val+a) = natural w (units w b) (split w a) := by
  simp only [add_comm b.val,split_weight,map_add,Pi.add_apply,natural,units_val]

end
end Linnik2.Redwood

end

/- RedwoodWindow -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade
open Caper (window disp)
open Briar (Point)
open Cinnamon (avg4)
variable {d m : ℕ} [NeZero Q] [NeZero d] [NeZero m]

lemma window_nn (b : (ZMod Q)ˣ) (i j k l : Fin n) : 0 ≤ window b i j k l := by
  unfold window baseWeight
  split_ifs <;> positivity

omit [NeZero Q] [NeZero d] in
lemma down (hd : d ∣ Q) (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    ZMod.castHom hd (ZMod d) (b.val+disp i j k l) =
    (ZMod.unitsMap hd b).val+disp i j k l := by
  simp only [disp,spark,map_add,map_sub,map_pow,map_ofNat]
  rfl

lemma split_window (hd : d ∣ Q) (hm : m ∣ Q) (hc : d.Coprime m) (he : Q = d*m)
    (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    window b i j k l = window (ZMod.unitsMap hd b) i j k l *
      baseWeight m ((ZMod.unitsMap hm b).val+disp i j k l) := by
  subst Q
  simp only [window,WheelCRT.baseWeight_mul hc,down]
  split <;> ring

def drift (n : ℕ) : Actions w n :=
  fun i j k l => split w (disp i j k l)

theorem sheet (hd : d ∣ Q) (hm : modulus w ∣ Q)
    (hc : d.Coprime (modulus w)) (he : Q = d*modulus w) (b : (ZMod Q)ˣ) :
    window (n:=n) b = layer w (window (ZMod.unitsMap hd b)) (drift w n)
      (natural w (units w (ZMod.unitsMap hm b))) := by
  funext i j k l
  rw [split_window hd hm hc he,layer,drift,natural_eq]

end
end Linnik2.Redwood

end

/- RedwoodAverageCRT -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade
open Caper (window disp)
open Briar (Point)
open Cinnamon (avg4)
variable {d m : ℕ} [NeZero Q] [NeZero d] [NeZero m]

variable (hd : d ∣ Q) (hm : modulus w ∣ Q) (hc : d.Coprime (modulus w))

include hc in
lemma apart (F : (ZMod d)ˣ → w.Space → ℝ) :
    (𝔼 b, F (ZMod.unitsMap hd b) (units w (ZMod.unitsMap hm b))) = 𝔼 a, 𝔼 t, F a t := by
  let G (x : (ZMod d)ˣ × (ZMod (modulus w))ˣ) := F x.1 (units w x.2)
  have h : (𝔼 b, G (branch hd hm b)) = 𝔼 x, G x := by
    apply Complex.ofReal_injective
    simp only [Arcade.real_mean]
    exact sum_fibres _ (branch_onto hd hm hc) (fun x => (G x:ℂ))
  refine h.trans ?_
  rw [←univ_product_univ,expect_product]
  exact expect_congr rfl fun _ _ => Fintype.expect_equiv (units w).toEquiv _ _ (fun _ => rfl)

def newWindow (n : ℕ) (a : (ZMod d)ˣ) (t : w.Space) :=
  layer w (window a) (drift w n) (diluted w t)

def error (n : ℕ) (a : (ZMod d)ˣ) (t : w.Space) :=
  charge w (window a) (drift w n) t

lemma error_nn (n : ℕ) (a : (ZMod d)ˣ) (t : w.Space) : 0 ≤ error w n a t :=
  charge_nn w _ _ (window_nn _) t

end
end Linnik2.Redwood

end

/- RedwoodVolume -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade
open Caper (window disp)
open Briar (Point)
open Cinnamon (avg4)
variable {d m : ℕ} [NeZero Q] [NeZero d] [NeZero m]

def volume (n d : ℕ) [NeZero d] := 𝔼 a : (ZMod d)ˣ, avg4 (window (n:=n) a)
variable (hd : d ∣ Q) (hm : modulus w ∣ Q) (hc : d.Coprime (modulus w))
variable (he : Q = d*modulus w)

lemma volume_mass (n : ℕ) (h : Nat.Coprime 3 Q) :
    (𝔼 a, Briar.mass n h a) = volume n Q := by
  simp only [Briar.mass,volume,Briar.value,avg4,Larch.port_eq,Pi.one_apply,one_mul]

lemma new_mass (n : ℕ) (d : ℕ) [NeZero d] :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, avg4 (newWindow w n a t)) = volume n d := by
  simp only [newWindow,layer_mean,volume]

include hd hm hc he in
lemma natural_mass (n : ℕ) :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, avg4 (layer w (window a) (drift w n) (natural w t))) =
      volume n Q := by
  rw [←apart w hd hm hc]
  exact expect_congr rfl fun b _ => congrArg avg4 (sheet w hd hm hc he b).symm

include hd hm hc he in
theorem mean_error (n : ℕ) :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, error w n a t) = volume n Q - center w*volume n d := by
  simp only [error,charge_mean,expect_sub_distrib,←mul_expect,natural_mass w hd hm hc he]
  rfl

end
end Linnik2.Redwood

end

/- RedwoodBoard -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade
open Caper (window disp)
open Briar (Point)
open Cinnamon (avg4)
variable {d m : ℕ} [NeZero Q] [NeZero d] [NeZero m]

open Linnik2.Finch.Gannet.Canopy
open Banyan (OfferAt)
variable {A ε z : ℝ}

def ValidPrice (W : Point n) (z : ℝ) :=
  ∃ (F : OfferAt n) (Y : (Fin n → ℝ) → ℝ),
    Ready F Y ∧ (∀ u, fair u → menu W u ≤ Y u) ∧ F.quote ≤ z

def PriceAt (n Q : ℕ) [NeZero Q] (z : ℝ) :=
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ z ∧ ∀ b, Charge b n (F b)

theorem price (hd : d ∣ Q) (hm : modulus w ∣ Q)
    (hc : d.Coprime (modulus w)) (he : Q = d*modulus w)
    (F : (ZMod d)ˣ → w.Space → ℝ)
    (hf : ∀ a t, ValidPrice (newWindow w n a t) (F a t))
    (hb : (𝔼 a, 𝔼 t, F a t)+4.09754*(volume n Q - center w*volume n d) ≤ z) :
    PriceAt n Q z := by
  let X (a : (ZMod d)ˣ) (t : w.Space) := F a t+4.09754*error w n a t
  refine ⟨fun b => X (ZMod.unitsMap hd b) (units w (ZMod.unitsMap hm b)),?_,?_⟩
  · rw [apart w hd hm hc X]
    simpa only [X,expect_add_distrib,←mul_expect,mean_error w hd hm hc he] using hb
  intro b
  let a := ZMod.unitsMap hd b
  let t := units w (ZMod.unitsMap hm b)
  obtain ⟨B,Y,hB,hY,hq⟩ := hf a t
  refine ⟨B,Y,newWindow w n a t,error w n a t,hB,error_nn ..,?_,hY,add_le_add_left hq _⟩
  rw [sheet w hd hm hc he]
  exact cover w _ _ (window_nn _) t

end
end Linnik2.Redwood

end

/- RedwoodMain -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Blue Kiln Blue.Lathe Arcade Filter
open Linnik2.Finch.Gannet.Canopy
variable {A ε : ℝ} {q d : ℕ}

lemma base_exists (q : ℕ) :
    ∃ Q, NeZero Q ∧ Nat.Coprime 3 Q ∧ (3 ≤ q → Shell (rack q) Q) := by
  by_cases hq : 3 ≤ q
  · have ht : 2 ∣ rack q := Nat.dvd_of_mem_primeFactors (ground_two (by omega : 2 ≤ q))
    have hs : 3 ∣ rack q :=
      Nat.dvd_of_mem_primeFactors (ground_low (Nat.mem_primesLE.mpr ⟨hq,Nat.prime_three⟩))
    obtain ⟨Q,s⟩ := shell_exists ht hs
    let : NeZero Q := ⟨s.sq.ne_zero⟩
    exact ⟨Q,inferInstance,s.coprime,fun _ => s⟩
  exact ⟨1,inferInstance,by decide,fun h => False.elim (hq h)⟩

def Criterion (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ (Q : ℕ) [NeZero Q], Shell (rack q) Q →
    PriceAt q.factorial Q (A * volume q.factorial Q + ε)

theorem Criterion.plan (h : Criterion A) : Plan A := by
  intro ε hε
  choose D hs using base_exists
  let (q : ℕ) : NeZero (D q) := (hs q).1
  let co := fun q => (hs q).2.1
  have sh : ∀ᶠ q : ℕ in atTop, Shell (rack q) (D q) :=
    (eventually_ge_atTop 3).mono (fun q hq => (hs q).2.2 hq)
  let C (q : ℕ) := PriceAt q.factorial (D q) (A * volume q.factorial (D q)+ε)
  let F (q : ℕ) : (ZMod (D q))ˣ → ℝ := if e : C q then e.choose else 0
  refine ⟨⟨D,fun _ => inferInstance,co,sh,F⟩,?_⟩
  filter_upwards [h ε hε,sh] with q hm ht
  have e : C q := hm (D q) ht
  change (𝔼 b, F q b) ≤ A*(𝔼 b, Briar.mass q.factorial (co q) b)+ε ∧ ∀ b, Charge b q.factorial (F q b)
  rw [volume_mass]
  simp only [F,dite_eq_left e]
  exact e.choose_spec

end
end Linnik2.Redwood

end

/- RedwoodCore -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Blue Kiln Blue.Lathe Arcade Filter
open Linnik2.Finch.Gannet.Canopy
variable {A ε : ℝ} {q d : ℕ}

def standard (d : ℕ) := Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p

lemma divides (hd : standard d) (hq : d ≤ q) (s : Shell (rack q) Q) : d ∣ Q := by
  have he : d.primeFactors ⊆ Q.primeFactors := by
    intro p hp
    have hv := hd.2 p hp
    rw [s.factors,mem_erase,mem_erase]
    exact ⟨by omega,by omega,ground_low (Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans hq,
        Nat.prime_of_mem_primeFactors hp⟩)⟩
  have h := prod_dvd_prod_of_subset _ _ (fun n => n) he
  rwa [Nat.prod_primeFactors_of_squarefree hd.1,Nat.prod_primeFactors_of_squarefree s.sq] at h

def plots (m : ℕ) : Plot :=
  ⟨m.primeFactors,fun _ h => Nat.prime_of_mem_primeFactors h⟩

lemma modulus_plots {m : ℕ} (hs : Squarefree m) :
    modulus (plots m) = m := by
  have h := prod_attach m.primeFactors (fun t => t)
  exact h.trans (Nat.prod_primeFactors_of_squarefree hs)

def extras (Q d : ℕ) := plots (Q/d)

lemma extras_eq (h : d ∣ Q) (hs : Squarefree Q) :
    Q = d*modulus (extras Q d) := by
  rw [extras,modulus_plots (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd h)),Nat.mul_div_cancel' h]

end
end Linnik2.Redwood

end

/- RedwoodThreshold -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Blue Kiln Blue.Lathe Arcade Filter
open Linnik2.Finch.Gannet.Canopy
variable {A ε : ℝ} {q d : ℕ}

variable {B δ η : ℝ} [NeZero Q] [NeZero d]

lemma volume_nn (n : ℕ) :
    0 ≤ volume n d :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => window_nn ..

lemma add_price {X U V c : ℝ} (hA : A ≤ 4.09754)
    (hr : B+(4.09754-A)*δ+4.09754*η ≤ A)
    (hv : 0 ≤ V) (hx : X ≤ B*V+ε)
    (hu : U ≤ (1+δ)*V) (hc : 1-η ≤ c) :
    X + 4.09754*(U-c*V) ≤ A*U+ε := by
  linarith only [hx,mul_le_mul_of_nonneg_right hr hv,mul_le_mul_of_nonneg_right hc hv,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hA)]

def Reserve (w : Plot) (n d : ℕ) [NeZero d] (B ε : ℝ) :=
  ∃ F : (ZMod d)ˣ → w.Space → ℝ,
    (∀ a t, ValidPrice (newWindow w n a t) (F a t)) ∧
    (𝔼 a, 𝔼 t, F a t) ≤ B*volume n d + ε

lemma to_price (hd : d ∣ Q) (hs : Squarefree Q)
    (hA : A ≤ 4.09754) (hr : B+(4.09754-A)*δ+4.09754*η ≤ A)
    (hu : volume n Q ≤ (1+δ)*volume n d)
    (hc : 1-η ≤ center (extras Q d)) (h : Reserve (extras Q d) n d B ε) :
    PriceAt n Q (A*volume n Q+ε) := by
  obtain ⟨F,hf,hb⟩ := h
  have he := extras_eq hd hs
  have hx : d.Coprime (modulus (extras Q d)) :=
    Nat.coprime_of_squarefree_mul (he ▸ hs : Squarefree (d*modulus (extras Q d)))
  have hm : modulus (extras Q d) ∣ Q := (dvd_mul_left _ d).trans (dvd_of_eq he.symm)
  exact price _ hd hm hx he F hf (add_price hA hr (volume_nn _) hb hu hc)

end
end Linnik2.Redwood

end

/- RedwoodGoal -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Blue Kiln Blue.Lathe Arcade Filter
open Linnik2.Finch.Gannet.Canopy
variable {A ε : ℝ} {q d : ℕ}

variable {B δ η : ℝ} [NeZero Q] [NeZero d]

def Estimate (d : ℕ) [NeZero d] (B δ η : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ (Q : ℕ) [NeZero Q], Shell (rack q) Q →
    volume q.factorial Q ≤ (1+δ)*volume q.factorial d ∧
    1-η ≤ center (extras Q d) ∧
    Reserve (extras Q d) q.factorial d B ε

theorem Estimate.criterion (h : Estimate d B δ η) (hd : standard d)
    (hA : A ≤ 4.09754) (hr : B+(4.09754-A)*δ+4.09754*η ≤ A) :
    Criterion A := by
  intro ε hε
  filter_upwards [eventually_ge_atTop d,h ε hε] with q hq ht
  intro Q _ s
  obtain ⟨hu,hc,hf⟩ := ht Q s
  exact to_price (divides hd hq s) s.sq hA hr hu hc hf

theorem Estimate.frozen (h : Estimate d B δ η) (hd : standard d)
    (hA : B+3.22254*δ+4.09754*η < 7/8) (hδ : 0 ≤ δ) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  let c := B+3.22254*δ+4.09754*η
  let e := min ((7/8-c)/(2*(1+δ))) (1/8)
  have hc : 0 < 7/8-c := sub_pos.mpr hA
  have hp : 0 < e := lt_min (by positivity) (by norm_num)
  have hq : e ≤ 1/8 := min_le_right _ _
  have he : e ≤ (7/8-c)/(2*(1+δ)) := min_le_left _ _
  have hf := (le_div_iff₀ (by positivity : (0:ℝ)<2*(1+δ))).mp he
  unfold c at hf hc
  exact (h.criterion (A:=7/8-e) hd (by linarith only [hp]) (by linarith only [hf,hc])).plan.frozen
    (by linarith only [hq]) (by linarith only [hp])

end
end Linnik2.Redwood

end

/- RedwoodEuler -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)

open Avenue

def charge127 (p : ℕ) : ℕ :=
  if 127 < p ∧ p.gcd (Nat.factorial 127) = 1 then
    1000000000000 / ((p-1)^2) + 1 else 0

def day127 :=
  run (fun i => run (fun j => charge127 (128*i+j)) 128) 512

theorem fine127 : day127 = 1324733636 := by decide +kernel

lemma priced127 : (∑ p ∈ range 65536, charge127 p) = 1324733636 := by
  have h := fine127
  simp only [day127,run_sum] at h
  rw [partition] at h
  exact h

end
end Linnik2.Redwood

end

/- RedwoodHead -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
variable {q d H : ℕ} {S : Finset ℕ}

def drop (q : ℕ) := 1 / ((q:ℝ)-1)^2

lemma drop_nn (q : ℕ) : 0 ≤ drop q := by unfold drop; positivity

lemma digit_bound (hp : q.Prime) (ht : 127 < q) :
    drop q ≤ (charge127 q:ℝ)/1000000000000 := by
  have h : q.gcd (Nat.factorial 127) = 1 :=
    hp.coprime_iff_not_dvd.mpr (fun e => ht.not_ge (hp.dvd_factorial.mp e))
  have hb : (0:ℝ)<q-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  unfold drop
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  have hi : 1000000000000 ≤ (q-1)^2 * charge127 q := by
    rw [charge127,ite_eq_left ⟨ht,h⟩]
    exact (Nat.lt_mul_div_succ _ (pow_pos (by omega) 2)).le
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hi
  push_cast [Nat.cast_sub hp.one_lt.le] at hh
  exact hh

lemma head127 (hs : ∀ q ∈ S, q.Prime ∧ 127 < q ∧ q < 65536) :
    ∑ q ∈ S, drop q ≤ 0.001324733636 := by
  have h := sum_le_sum (s:=S) fun q h => digit_bound (hs q h).1 (hs q h).2.1
  rw [←sum_div,←Nat.cast_sum] at h
  have hi : S ⊆ range 65536 := fun q h => mem_range.mpr (hs q h).2.2
  have hb := sum_le_sum_of_subset_of_nonneg (f:=charge127) hi (by intros;omega)
  rw [priced127] at hb
  refine h.trans ?_
  have h' : (↑(∑ x ∈ S, charge127 x):ℝ) ≤ 1324733636 := by exact_mod_cast hb
  linarith only [h']

end
end Linnik2.Redwood

end

/- RedwoodTail -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
variable {q d H : ℕ} {S : Finset ℕ}

def ramp (n : ℕ) := 1 / ((n:ℝ)-2)

lemma step (hq : 3 ≤ q) : drop q ≤ -(ramp (q+1)-ramp q) := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h₁ : (0:ℝ)<q-1 := by linarith only [h]
  have h₂ : (0:ℝ)<q-2 := by linarith only [h]
  simp only [drop,ramp,Nat.cast_add,Nat.cast_one,neg_sub,show (q:ℝ)+1-2=q-1 by ring]
  field_simp
  linarith only [h]

lemma tail_sum (hH : 3 ≤ H) (hs : ∀ q ∈ S, H ≤ q) : (∑ q ∈ S, drop q) ≤ ramp H := by
  let N := H + S.sup id + 1
  have hn : H ≤ N := by unfold N;omega
  have hi : S ⊆ Ico H N := by
    intro q hq
    have he : q ≤ S.sup id := le_sup (f:=id) hq
    exact mem_Ico.mpr ⟨hs q hq,by unfold N;omega⟩
  have ht := sum_le_sum (s:=Ico H N) fun q h => step (hH.trans (mem_Ico.mp h).1)
  rw [sum_neg_distrib,sum_Ico_sub ramp hn,neg_sub] at ht
  have hv : (3:ℝ) ≤ N := by exact_mod_cast hH.trans hn
  have hN : 0 ≤ ramp N := one_div_nonneg.mpr (by linarith only [hv])
  exact (sum_le_sum_of_subset_of_nonneg hi (fun q _ _ => drop_nn q)).trans
    (ht.trans (sub_le_self _ hN))

end
end Linnik2.Redwood

end

/- RedwoodLevel -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
variable {q d H : ℕ} {S : Finset ℕ}

lemma density (hs : ∀ q ∈ S, q.Prime) :
    1-(∑ q ∈ S, drop q) ≤ ∏ q ∈ S, level q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [sum_insert hq,prod_insert hq]
    have hv := (level_range (hs q (mem_insert_self q S))).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hs i (mem_insert_of_mem hi))) hv)
    have h : level q = 1-drop q := rfl
    rw [h]
    linarith only [mul_nonneg (drop_nn q) (sum_nonneg (s:=S) (fun i _ => drop_nn i))]

theorem min_level (hw : ∀ q ∈ w.primes, 127 < q) :
    1-0.00134 ≤ center w := by
  have h := head127 (S:=w.primes.filter (· < 65536)) (by
    intro q hq
    obtain ⟨hm,ht⟩ := mem_filter.mp hq
    exact ⟨w.prop _ hm,hw _ hm,ht⟩)
  have g := tail_sum (H:=65536) (S:=w.primes.filter (¬ · < 65536))
    (by decide) (fun q hq => Nat.le_of_not_lt (mem_filter.mp hq).2)
  have he := sum_filter_add_sum_filter_not w.primes (· < 65536) drop
  have hv : (∑ q ∈ w.primes, drop q) ≤ 0.00134 := by
    rw [←he]
    exact (add_le_add h g).trans (by norm_num [ramp])
  have hs : center w = ∏ q ∈ w.primes, level q :=
    prod_attach w.primes level
  rw [hs]
  exact (sub_le_sub_left hv _).trans (density w.prop)

end
end Linnik2.Redwood

end

/- RedwoodAdjoint -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

lemma adjoint (F G : ZMod Q → ℝ) :
    (𝔼 x, F x * push n G x) = 𝔼 x, pullback n F x * G x := by
  simp only [push,pullback,mul_expect,expect_mul]
  rw [expect_comm,expect_comm (f:=fun x i => F (x-spark i)*G x)]
  refine expect_congr rfl fun i _ => ?_
  exact Fintype.expect_equiv (Equiv.addRight (spark i)) _ _ fun x => by simp

lemma shift_energy (n : ℕ) (F : ZMod Q → ℝ) :
    (𝔼 x, F x*avg4 (fun i j k l : Fin n => F (x+disp i j k l))) =
      𝔼 x, Arcade.drift n 0 2 F x ^ 2 := by
  have e (x : ZMod Q) :
      avg4 (fun i j k l : Fin n => F (x+disp i j k l)) =
      push n (push n (pullback n (pullback n F))) x := by
    simp only [avg4,push,pullback,disp,←add_sub_assoc,←add_assoc]
  simp only [e]
  rw [adjoint,adjoint]
  simp only [sq]
  rfl

end
end Linnik2.Redwood

end

/- RedwoodEnergy -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

def corr (n : ℕ) (b : (ZMod Q)ˣ) :=
  avg4 (fun i j k l : Fin n => baseWeight Q (b.val+disp i j k l))
def energy (d : ℕ) := ∑ r ∈ d.divisors, tailMoment r 2

lemma energy_formula [NeZero n] (h : Wide Q n) :
    (𝔼 b : (ZMod Q)ˣ, corr n b) = energy Q := by
  let F := fun x : ZMod Q => avg4 (fun i j k l : Fin n => baseWeight Q (x+disp i j k l))
  change (𝔼 b : (ZMod Q)ˣ, F b.val) = _
  rw [restrict_units]
  exact (shift_energy n (baseWeight Q)).trans
    (h.mass (Subset.refl _) _ (fun x => (Arcade.complete h.sq x).symm) 0 2)

lemma lower_energy [NeZero n] (h : Wide d n) (hd : d ∣ Q) :
    (𝔼 b, corr n (ZMod.unitsMap hd b)) = energy d := by
  rw [←energy_formula h]
  apply Complex.ofReal_injective
  simp only [Arcade.real_mean]
  exact sum_fibres (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd) (fun x => (corr n x:ℂ))

end
end Linnik2.Redwood

end

/- RedwoodSelect -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

open Caper (select lower face)
lemma peel (h : Nat.Coprime 3 d) (hd : 3*d ∣ Q) (x : ZMod Q) :
    select hd x =
    3*baseWeight d (lower ((dvd_mul_left d 3).trans hd) x) -
      2*baseWeight (3*d) (lower hd x) := by
  rw [Caper.lower_weight ((dvd_mul_right 3 d).trans hd) ((dvd_mul_left d 3).trans hd) h,select]
  have hz (z : ZMod 3) : baseWeight 3 z = if z = 0 then 0 else 3/2 := by
    simp only [baseWeight,isUnit_iff_ne_zero,show Nat.totient 3 = 2 by decide]
    split_ifs <;> norm_num
    tauto
  rw [hz]
  split <;> ring

lemma as_corr (h : Nat.Coprime 3 d) (hd : 3*d ∣ Q) (b : (ZMod Q)ˣ) :
    avg4 (window (n:=n) (face hd b)) =
      3*corr n (ZMod.unitsMap ((dvd_mul_left d 3).trans hd) b) -
      2*corr n (ZMod.unitsMap hd b) := by
  let F (i j k l : Fin n) := select hd (b.val+disp i j k l)
  have he : avg4 (window (n:=n) (face hd b)) = avg4 F := by
    unfold F
    by_cases ht : (ZMod.unitsMap ((dvd_mul_right 3 d).trans hd) b).val = -1
    · simp only [Caper.as_window,ht,ite_true]
    simp only [Caper.as_window,ite_eq_right ht,Caper.reflect_avg]
  rw [he]
  simp only [avg4,F,peel h,lower,down,corr,expect_sub_distrib,←mul_expect]

end
end Linnik2.Redwood

end

/- RedwoodExact -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

omit [NeZero Q] [NeZero d] in
lemma subwide (h : Wide Q n) (hd : d ∣ Q) : Wide d n :=
  ⟨h.sq.squarefree_of_dvd hd,Odd.of_dvd_nat h.odd hd,h.cycle.of_dvd hd⟩

theorem exact_volume [NeZero n] (h : Wide (3*d) n) :
    volume n d = 3*energy d - 2*energy (3*d) := by
  have hd := dvd_mul_left d 3
  have hc := Nat.coprime_of_squarefree_mul h.sq
  have he := Caper.face_mean hc (dvd_refl (3*d)) (fun b => avg4 (window (n:=n) b))
  simp only [as_corr hc,expect_sub_distrib,←mul_expect] at he
  refine he.symm.trans ?_
  rw [lower_energy (subwide h hd),lower_energy h]

omit [NeZero Q] [NeZero d] in
lemma energy_delta (hd : d ∣ Q) (hQ : Q ≠ 0) :
    energy Q - energy d = ∑ r ∈ Q.divisors \ d.divisors, tailMoment r 2 := by
  rw [sum_sdiff_eq_sub (Nat.divisors_subset_of_dvd hQ hd)]
  rfl

end
end Linnik2.Redwood

end

/- RedwoodIncrease -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

omit [NeZero Q] [NeZero d] in
lemma diff_subset (hc : Nat.Coprime 3 Q) (hQ : Q ≠ 0) (h : d ≠ 0) :
    Q.divisors \ d.divisors ⊆ (3*Q).divisors \ (3*d).divisors := by
  intro r hr
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
  have hs := Nat.dvd_of_mem_divisors ha
  refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hs.trans (dvd_mul_left _ _),by positivity⟩,?_⟩
  intro ht
  exact hb (Nat.mem_divisors.mpr
    ⟨(hc.of_dvd_right hs).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors ht),h⟩)

theorem increase [NeZero n] (h : Wide (3*Q) n) (hd : d ∣ Q) :
    volume n Q - volume n d ≤ ∑ r ∈ Q.divisors \ d.divisors, tailMoment r 2 := by
  have hh := Nat.mul_dvd_mul_left 3 hd
  have h₁ := energy_delta hd (NeZero.ne _)
  have h₂ := energy_delta hh (NeZero.ne _)
  have h₃ := sum_le_sum_of_subset_of_nonneg (diff_subset (Nat.coprime_of_squarefree_mul h.sq)
    (NeZero.ne _) (NeZero.ne d)) (fun r _ _ => tailMoment_nonneg r 2)
  rw [exact_volume h,exact_volume (subwide h hh)]
  linarith only [h₁,h₂,h₃]

end
end Linnik2.Redwood

end

/- RedwoodData -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

open Avenue
variable {q H : ℕ} {S : Finset ℕ}

def den (q : ℕ) := if ord q ≤ 160 then ord q ^ 4 else ord q ^ 3
def num (q : ℕ) := if ord q ≤ 160 then T q 2 else q^2

def grain (q : ℕ) := 1000000000000*num q / (den q * tot q^2) + 1

def active (H q : ℕ) :=
  if (q % 3 ≠ 0 ∧ (Nat.factorial H) % q ≠ 0) then grain q else 0

lemma audit127 : Sumac.test (active 127) ≤ 248200000 := by decide +kernel

end
end Linnik2.Redwood

end

/- RedwoodGrain -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

open Avenue
variable {q H : ℕ} {S : Finset ℕ}

lemma den_pos (hg : good q = true) : 0 < den q := by
  have := ord_positive hg
  unfold den
  split <;> positivity

lemma num_bound (hg : good q = true) : prim q 2 * (den q:ℝ) ≤ num q := by
  have ho := ((good_iff q).mp hg).2.1
  have hn := ord_positive hg
  by_cases h : ord q ≤ 160
  · rw [den,num,ite_eq_left h,ite_eq_left h,Nat.cast_pow]
    exact (prim_scaled hg h (show 1 ≤ 2 by decide) (by decide)).le
  rw [den,num,ite_eq_right h,ite_eq_right h,Nat.cast_pow,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (prim_bound ho (ord_eq hg) 1)
    (by positivity : (0:ℝ) ≤ (ord q:ℝ)^3)).trans ?_
  field_simp
  exact le_rfl

lemma grain_bound (hg : good q = true) :
    tailMoment q 2 ≤ (grain q:ℝ)/1000000000000 := by
  have hp : 0 < tot q := (tot_eq hg) ▸ Nat.totient_pos.mpr ((good_iff q).mp hg).2.1.pos
  have hd := den_pos hg
  have he : 1000000000000*num q ≤ (den q*tot q^2)*grain q :=
    (Nat.lt_mul_div_succ _ (by positivity)).le
  have hh := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast at hh
  rw [tailMoment,tot_eq hg]
  refine (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_
  apply le_of_mul_le_mul_left _ (show 0 < (den q:ℝ) by positivity)
  linarith only [hh,num_bound hg]

end
end Linnik2.Redwood

end

/- RedwoodFinite -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

open Avenue
variable {q H : ℕ} {S : Finset ℕ}

lemma certified (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ q < 16384 ∧
    ¬3 ∣ q ∧ ¬q ∣ H.factorial) :
    (∑ q ∈ S, tailMoment q 2) ≤ (Sumac.test (active H):ℝ)/1000000000000 := by
  have hg (q) (hq : q ∈ S) : good q = true :=
    (good_iff q).mpr ⟨(h q hq).2.2.1,(h q hq).1,(h q hq).2.1⟩
  have hs : S ⊆ oddSquarefreeDenominators 16383 := by
    rw [head_eq]
    exact fun q hq => mem_filter.mpr ⟨mem_range.mpr (h q hq).2.2.1,hg q hq⟩
  have hr (q) (hq : q ∈ S) : tailMoment q 2 ≤ (active H q:ℝ)/1000000000000 := by
    have hn : q % 3 ≠ 0 ∧ H.factorial % q ≠ 0 :=
      ⟨fun e => (h q hq).2.2.2.1 (Nat.dvd_of_mod_eq_zero e),
       fun e => (h q hq).2.2.2.2 (Nat.dvd_of_mod_eq_zero e)⟩
    rw [active,ite_eq_left hn]
    exact grain_bound (hg q hq)
  refine (sum_le_sum hr).trans ?_
  rw [←sum_div,←Nat.cast_sum,Sumac.test_eq]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg hs (by intros;omega))) (by norm_num)

end
end Linnik2.Redwood

end

/- RedwoodQuartic -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r : ℕ} [NeZero Q] [NeZero d] [NeZero r]

open Avenue
variable {q H : ℕ} {S : Finset ℕ}

lemma expand_g (q : ℕ) :
    g q = 0.00035*tailMoment q 1+0.235*tailMoment q 2+4.5*tailMoment q 3 := by
  unfold g tailMoment
  ring

theorem large_fourth (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q) :
    ∑ q ∈ S, tailMoment q 2 ≤ 0.00044323 := by
  have h₁ := Avenue.tail h ht
  have h₂ := sum_le_sum (s:=S) (fun q _ => Briar.convex 0.233 q)
  have h₃ := Marjoram.main h ht
  simp only [expand_g,sum_add_distrib,←mul_sum] at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem above127 (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ ¬3 ∣ q ∧ ¬q ∣ Nat.factorial 127) :
    ∑ q ∈ S, tailMoment q 2 ≤ 0.00069143 := by
  rw [←sum_filter_add_sum_filter_not S (· < 16384)]
  have hh : (∑ q ∈ S.filter (· < 16384), tailMoment q 2) ≤ 0.0002482 := by
    refine (certified (H:=127) ?_).trans ?_
    · intro q hq
      obtain ⟨hm,ht⟩ := mem_filter.mp hq
      have hg := h q hm
      exact ⟨hg.1,hg.2.1,ht,hg.2.2⟩
    have he : (Sumac.test (active 127):ℝ) ≤ 248200000 := by exact_mod_cast audit127
    linarith only [he]
  refine (add_le_add hh (large_fourth (fun q hq => ?_) (fun q hq => ?_))).trans (by norm_num)
  · obtain ⟨a,b,_⟩ := h q (mem_filter.mp hq).1
    exact ⟨a,b⟩
  exact Nat.le_of_not_lt (mem_filter.mp hq).2

end
end Linnik2.Redwood

end

/- RedwoodBase -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r q : ℕ}

def All127 (d : ℕ) := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 127 → p ∣ d
def smallPrimes := ((Nat.factorial 127).primeFactors.erase 2).erase 3
def core := ∏ p ∈ smallPrimes, p

lemma small_sub : smallPrimes ⊆ (Nat.factorial 127).primeFactors :=
  (erase_subset ..).trans (erase_subset ..)

lemma core_set : core.primeFactors = smallPrimes :=
  Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (small_sub hp))

lemma at_least (hp : q.Prime) (h₂ : q ≠ 2) (h₃ : q ≠ 3) : 5 ≤ q := by
  have h := hp.two_le
  have h₄ : q ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
  omega

theorem core_std : standard core := by
  have hd : core ∣ ∏ p ∈ (Nat.factorial 127).primeFactors, p :=
    prod_dvd_prod_of_subset _ _ _ small_sub
  refine ⟨fun _ h => Nat.squarefree_prod_primeFactors (Nat.factorial 127) _ (h.trans hd),?_⟩
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  rw [core_set,smallPrimes,mem_erase,mem_erase] at hp
  exact at_least h hp.2.1 hp.1

instance : NeZero core := ⟨core_std.1.ne_zero⟩

theorem core_full : All127 core := by
  intro p hp hl hu
  refine Nat.dvd_of_mem_primeFactors ?_
  rw [core_set,smallPrimes,mem_erase,mem_erase]
  exact ⟨by omega,by omega,Nat.mem_primeFactors.mpr
    ⟨hp,hp.dvd_factorial.mpr hu,(Nat.factorial_pos _).ne'⟩⟩

end
end Linnik2.Redwood

end

/- RedwoodSupport -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r q : ℕ}

lemma no_three (h : Wide (3*Q) n) : ¬3 ∣ Q :=
  Nat.prime_three.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul h.sq)

lemma wide5 (h : Wide (3*Q) n) (hp : q.Prime) (he : q ∣ Q) : 5 ≤ q := by
  have ho : Odd q := h.odd.of_dvd_nat (he.trans (dvd_mul_left _ _))
  exact at_least hp (fun e => (by decide : ¬Odd 2) (e ▸ ho))
    (fun e => no_three h (e ▸ he))

lemma divisor (h : Wide (3*Q) n) (hd : All127 d) (hd' : d ≠ 0)
    (hr : r ∣ Q) (hc : r ∣ Nat.factorial 127) : r ∣ d := by
  have hs := (subwide h (hr.trans (dvd_mul_left _ _))).sq
  have ht : r.primeFactors ⊆ d.primeFactors := by
    intro p hp
    have hf := Nat.prime_of_mem_primeFactors hp
    have hv := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hf,hd _ hf (wide5 h hf (hv.trans hr))
      (hf.dvd_factorial.mp (hv.trans hc)),hd'⟩
  exact (Nat.prod_primeFactors_of_squarefree hs) ▸
    ((prod_dvd_prod_of_subset _ _ (fun n => n) ht).trans (Nat.prod_primeFactors_dvd d))

lemma extras_high (h : Wide (3*Q) n) (hd : All127 d) (hz : d ∣ Q)
    (p : ℕ) (hp : p ∈ (extras Q d).primes) : 127 < p := by
  have hs := (subwide h (dvd_mul_left Q 3)).sq
  have hm : p ∣ Q/d := Nat.dvd_of_mem_primeFactors hp
  have hc := Nat.coprime_of_squarefree_mul
    (show Squarefree (d*(Q/d)) by rw [Nat.mul_div_cancel' hz];exact hs)
  have hh := Nat.prime_of_mem_primeFactors hp
  by_contra! he
  have hg := hd _ hh (wide5 h hh (hm.trans (Nat.div_dvd_of_dvd hz))) he
  exact hh.coprime_iff_not_dvd.mp (hc.of_dvd_left hg) hm

end
end Linnik2.Redwood

end

/- RedwoodScale -/
section
namespace Linnik2.Redwood
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (window disp)
open Cinnamon (avg4)
variable {d r q : ℕ}

lemma has_pack (hd : All127 d) : Caper.Filled (3*d) := by
  intro p hp
  have h : ∀ p ∈ Cinnamon.pack, Nat.Prime p ∧ 5 ≤ p ∧ p ≤ 127 := by decide
  obtain ⟨ha,hb,hc⟩ := h p hp
  exact (hd _ ha hb hc).trans (dvd_mul_left _ _)

lemma has_35 (hd : All127 d) : 35 ∣ d :=
  (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd
    (hd 5 (by decide) (by decide) (by decide)) (hd 7 (by decide) (by decide) (by decide))

variable [NeZero Q] [NeZero d] [NeZero n]

lemma scaled_floor (h : Wide (3*d) n) (hd : All127 d) (hn : 2520 ∣ n) :
    0.992822 ≤ Caper.gain*volume n d := by
  have ht := (Caper.board h (has_35 hd) (has_pack hd) hn).1
  simpa only [Caper.total,←mul_expect,volume] using ht

lemma shifted (h : Wide (3*Q) n) (hd : All127 d) (hz : d ∣ Q) :
    volume n Q - volume n d ≤ 0.00069143 := by
  refine (increase h hz).trans (above127 ?_)
  intro q hq
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hq
  have hr := Nat.dvd_of_mem_divisors hu
  have hs := subwide h (hr.trans (dvd_mul_left _ _))
  exact ⟨hs.odd,hs.sq,fun h₃ => no_three h (h₃.trans hr),
    fun hf => hv (Nat.mem_divisors.mpr
      ⟨divisor h hd (NeZero.ne _) hr hf,NeZero.ne _⟩)⟩

end
end Linnik2.Redwood

end
