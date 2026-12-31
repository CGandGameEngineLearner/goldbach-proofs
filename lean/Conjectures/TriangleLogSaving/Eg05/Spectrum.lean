import Conjectures.TriangleLogSaving.Eg05.Eligible

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

abbrev Mark := ℕ → Seed → ℝ
abbrev Tone (L : ℕ) := ZMod L × ZMod L

variable {M W k j L : ℕ} [NeZero L] {U : Box} {a : Core} {x y : Seed}
  {S T : Finset Seed} {J : Finset ℕ}

def plain : Mark := fun _ _ => 1
def phi (k : ℕ) (x : Seed) (t : Tone L) :=
  wave t.1 (labelX k x) * wave t.2 (labelY k x)
def rays (U : Box) (k : ℕ) (a : Core) := (U.eligible k).filter fun x => stem x = a
def signal (U : Box) (f : Mark) (k : ℕ) (a : Core) (t : Tone L) :=
  ∑ x ∈ rays U k a, ((load (twig x) * f k x : ℝ):ℂ) * phi k x t
def beam (U : Box) (J : Finset ℕ) (f : Mark) (a : Core) (t : Tone L) :=
  ∑ k ∈ J, signal U f k a t

def dot (U : Box) (J : Finset ℕ) (D : Finset (Tone L)) (f g : Mark) :=
  (∑ a ∈ U.nodes, ∑ t ∈ D, (mass2 a:ℂ)*beam U J f a t * conj (beam U J g a t))/L^2
def power (U : Box) (J : Finset ℕ) (D : Finset (Tone L)) (f : Mark) :=
  (∑ a ∈ U.nodes, ∑ t ∈ D, mass2 a * ‖beam U J f a t‖^2)/(L:ℝ)^2

lemma dot_eq (U : Box) (J : Finset ℕ) (D : Finset (Tone L)) (f : Mark) :
    dot U J D f f = (power U J D f:ℂ) := by
  simp only [dot,power,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_natCast,mul_assoc,Complex.mul_conj']

lemma power_nonneg (U : Box) (J : Finset ℕ) (D : Finset (Tone L)) (f : Mark) :
    0 ≤ power U J D f :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mass2_nonneg _)
    (sq_nonneg _)) (sq_nonneg _)

lemma dot_diff (U : Box) (J : Finset ℕ) (D : Finset (Tone L)) (f g : Mark) :
    dot U J (univ \ D) f g = dot U J (univ : Finset (Tone L)) f g - dot U J D f g := by
  unfold dot
  rw [← sub_div,← sum_sub_distrib]
  simp_rw [sum_sdiff_eq_sub (subset_univ D)]

lemma power_diff (U : Box) (J : Finset ℕ) (D : Finset (Tone L)) (f : Mark) :
    power U J (univ \ D) f = power U J (univ : Finset (Tone L)) f - power U J D f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← dot_eq,← dot_eq,← dot_eq,dot_diff]

lemma dot_young (U : Box) (J : Finset ℕ) (D : Finset (Tone L)) (f g : Mark)
    {R : ℝ} (hr : 0 < R) :
    ‖dot U J D f g‖ ≤ R * power U J D f + power U J D g / R := by
  have h (a : Core) (t : Tone L) :
      ‖(mass2 a:ℂ)*beam U J f a t * conj (beam U J g a t)‖ ≤
      R * (mass2 a * ‖beam U J f a t‖^2) + mass2 a * ‖beam U J g a t‖^2 / R := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass2_nonneg _),
      RCLike.norm_conj]
    have hx (x y : ℝ) : x*y ≤ R*x^2 + y^2/R := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hr]
      nlinarith only [sq_nonneg (R*x-y),sq_nonneg (R*x),sq_nonneg y]
    convert mul_le_mul_of_nonneg_left (hx ‖beam U J f a t‖ ‖beam U J g a t‖)
      (mass2_nonneg a) using 1 <;> ring
  rw [dot,norm_div,norm_pow,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun t _ => h a t)))
    (by positivity)).trans_eq ?_
  simp only [power,sum_add_distrib,← mul_sum,← Finset.sum_div]
  ring

lemma rays_clash {R : Type*} [AddCommMonoid R] (U : Box) (k j : ℕ) (f : Seed × Seed → R) :
    (∑ p ∈ clash (U.eligible k) (U.eligible j), f p) =
    ∑ a ∈ U.nodes, ∑ x ∈ rays U k a, ∑ y ∈ rays U j a, f (x,y) := by
  let C := clash (U.eligible k) (U.eligible j)
  have h (p) (hp : p ∈ C) : stem p.1 ∈ U.nodes :=
    (Oct.points_mem.mp (mem_eligible.mp (mem_clash.mp hp).1.1).1).1
  rw [← sum_fiberwise_of_maps_to (g:=fun p => stem p.1) h f]
  refine sum_congr rfl fun a _ => ?_
  have he : C.filter (fun p => stem p.1 = a) = rays U k a ×ˢ rays U j a := by
    ext p
    simp only [C,mem_filter,mem_clash,mem_product,rays]
    constructor
    · rintro ⟨⟨⟨hx,hy⟩,he⟩,ha⟩
      exact ⟨⟨hx,ha⟩,hy,he.symm.trans ha⟩
    · rintro ⟨⟨hx,ha⟩,hy,hb⟩
      exact ⟨⟨⟨hx,hy⟩,ha.trans hb.symm⟩,ha⟩
  rw [he,sum_product]

private lemma split_wave_products (a b c d e f g i j : ℂ) :
    a * (b * c * (d * e)) * (f * g * (i * j)) = c * g * (a * b * f * (d * i * (e * j))) := by
  ring

lemma signal_point (k j : ℕ) (a : Core) (D : Finset (ZMod L)) (f g : Mark)
    (x y : Seed) (ha : stem x = a) :
    (∑ t ∈ D ×ˢ D, (mass2 a:ℂ) * (((load (twig x)*f k x:ℝ):ℂ) * phi k x t) *
      (((load (twig y)*g j y:ℝ):ℂ) * conj (phi j y t))) / L^2 =
      ((f k x*g j y:ℝ):ℂ) * entry k j D (x,y) := by
  rw [entry,shared,weight,ha,kernel,kernel,sum_product]
  simp only [phi,map_mul,Complex.ofReal_mul]
  rw [mul_assoc _ (_ / _) (_ / _),div_mul_div_comm,← mul_div_assoc,← mul_div_assoc,← sq]
  simp only [sum_mul,mul_sum]
  refine congrArg (fun s : ℂ => s/(L:ℂ)^2) ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [wave_sub]
  exact split_wave_products _ _ _ _ _ _ _ _ _

lemma signal_entry (U : Box) (k j : ℕ) (a : Core) (D : Finset (ZMod L)) (f g : Mark) :
    (∑ t ∈ D ×ˢ D, (mass2 a:ℂ)*signal U f k a t * conj (signal U g j a t))/L^2 =
    ∑ x ∈ rays U k a, ∑ y ∈ rays U j a,
      ((f k x * g j y:ℝ):ℂ) * entry k j D (x,y) := by
  simp only [signal,map_sum,map_mul,Complex.conj_ofReal,mul_sum,sum_mul]
  rw [sum_comm,Finset.sum_div]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun x hx => ?_
  exact signal_point k j a D f g x y (mem_filter.mp hx).2

lemma rotate_sums {A B C D : Type*} {R : Type*} [AddCommMonoid R]
    (X : Finset A) (Y : Finset B) (Z : Finset C) (T : Finset D) (f : A → B → C → D → R) :
    ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, ∑ d ∈ T, f a b c d =
    ∑ d ∈ T, ∑ c ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, f a b c d := by
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    enter [2,c,2,a]
    rw [sum_comm]
  conv_lhs =>
    enter [2,c]
    rw [sum_comm]
  rw [sum_comm]

lemma dot_expand (U : Box) (J : Finset ℕ) (D : Finset (ZMod L)) (f g : Mark) :
    dot U J (D ×ˢ D) f g = ∑ k ∈ J, ∑ j ∈ J,
      ∑ p ∈ clash (U.eligible k) (U.eligible j),
        ((f k p.1 * g j p.2:ℝ):ℂ) * entry k j D p := by
  simp only [dot,beam,map_sum,mul_sum,sum_mul]
  rw [rotate_sums,Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [rays_clash,Finset.sum_div]
  exact sum_congr rfl fun a _ => signal_entry U k j a D f g

def mainTones (M W L : ℕ) [NeZero L] := front M W L ×ˢ front M W L

lemma Ready.off_power {K : ℕ} (h : Ready U M W) (s : Scale M W) (r : Room M L)
    (m : Moduli J K W) :
    power U J (univ \ mainTones M W L) plain ≤ 36*(M:ℝ)^8*height M^14/K := by
  have hu : (univ : Finset (Tone L)) = (univ : Finset (ZMod L)) ×ˢ univ := by simp
  have he : (power U J (univ \ mainTones M W L) plain : ℂ) =
      ∑ k ∈ J, ∑ j ∈ J, defect U k j M W L := by
    rw [← dot_eq,dot_diff,hu,mainTones,dot_expand,dot_expand,← sum_sub_distrib]
    simp only [plain,defect,corr,mul_one,Complex.ofReal_one,one_mul,sum_sub_distrib]
  have ht := h.total_defect s r m
  rwa [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (power_nonneg _ _ _ _)] at ht

end EG05
end
