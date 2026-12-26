import Conjectures.Goldbach.Ogp06ModelDivisor.Load.Local

noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

def centered (W : ℕ → ℝ) (H : ℕ) (C : ℝ) (S : Finset ℕ) (n : ℕ) : ℂ :=
  ((W n - fee W H C S * presented W H S n:ℝ):ℂ)

lemma centered_bound (hw : Weight W) (H : ℕ) (C : ℝ) (S : Finset ℕ) (n : ℕ) :
    ‖centered W H C S n‖ ≤ W n + |fee W H C S| * presented W H S n := by
  rw [centered,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_nonneg (hw.pos _),abs_mul,abs_of_nonneg (presented_nn hw _ _ _)]

lemma centered_major (f : Form N k χ a) (hw : Estimates (wt k a) H S C) (hn : 0 < n) :
    ‖centered (wt k a) H C S n‖ ≤ 2 * prodAt (major (wt k a) 0) n := by
  refine (centered_bound f.weights H C S n).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ((mul_le_of_le_one_left
    (presented_nn f.weights _ _ _) hw.fee_unit).trans (hw.major_presented f hn))
  exact (prodAt_wt f.weights hn).symm.le.trans ((powers_under f.weights 0).prod_le n)

lemma missing_le (hp : Partner h W G r₀) (hi : I ⊆ link h H)
    (hP : ∀ n ∈ I, irregular H i (hop h n)) (ha : Under A U) :
    totalOn h I (prodAt A) G ≤ misses h H i (prodAt A) G :=
  total_mono ha.prod_nn hp.nonneg (fun _ hn => mem_filter.mpr ⟨hi hn,hP _ hn⟩)
    (fun _ _ => le_rfl)

theorem atyp_centered (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) (i : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C →
    ∀ I ⊆ link h H, (∀ n ∈ I, irregular H i (hop h n)) →
      ∀ g, Test G g → ‖corr h I (centered (wt k a) H C S) g‖ ≤ rate H (r₀-1/20) := by
  filter_upwards [hp.missing 0 i,rate_compare 2 (show r₀-8/100 < r₀-1/20 by linarith)]
    with H hm ht S C hw I hi he g hg
  have h₁ := powers_under f.weights 0
  have h₂ := marked_under f hw.parts.sep
  have ha := (missing_le hp hi he h₁).trans (hm _ h₁ _ hw.full)
  have hb := (missing_le hp hi he h₂).trans (hm _ h₂ _ hw.load_marked)
  have hx := weighted_rate hw.logpos hw.cost (abs_nonneg _) hb
  refine (total_two_corr (x:=1) hg hi (V:=prodAt (atPowers (wt k a)))
    (F:=prodAt (marked (wt k a) S (Spectrum.both H))) (y:=|fee (wt k a) H C S|) ?_).trans ?_
  · intro n hn
    have h₀ := (link_mem.mp (hi hn)).1.1
    rw [one_mul,prodAt_wt f.weights h₀]
    exact (centered_bound f.weights H C S n).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (presented_le f hw.parts.left hw.hl h₀) (abs_nonneg _)))
  rw [one_mul]
  have h₃ := ha.trans (rate_mono hw.hl (show r₀+1/10000-9/100 ≤ r₀-8/100 by linarith))
  have h₄ := hx.trans (rate_mono hw.hl
    (show r₀+4163/10000-9/100+ -(4155/10000) ≤ r₀-8/100 by linarith))
  linarith only [h₃,h₄,ht]

end OGP.Model
end
