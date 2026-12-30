import Sample120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

def mix (x : MatGroup n F) (z : ℕ → MatGroup n F) (S : Finset ℕ) (w : ℕ → F) : Prop :=
  ∀ j, entriesInv x j = ∑ i ∈ S, w i * entriesInv (z i) j

theorem matrix_mix (b : MatGroup n F) (X : Matrix (Fin n) (Fin n) F)
    (Z : ℕ → Matrix (Fin n) (Fin n) F) (S : Finset ℕ) (w : ℕ → F)
    (h : ∀ p q, X p q = ∑ i ∈ S, w i * Z i p q) (p q : Fin n) :
    (b.val * X * (b⁻¹).val) p q =
      ∑ i ∈ S, w i * (b.val * Z i * (b⁻¹).val) p q := by
  have e : X = ∑ i ∈ S, w i • Z i := by
    ext r s
    rw [Matrix.sum_apply]
    exact h r s
  rw [e,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem mix_conj (b x : MatGroup n F) (z : ℕ → MatGroup n F) (S : Finset ℕ) (w : ℕ → F)
    (h : mix x z S w) : mix (b*x*b⁻¹) (fun i => b*z i*b⁻¹) S w := by
  rintro ⟨d,p,q⟩
  cases d
  · have e (a : MatGroup n F) : (b*a*b⁻¹)⁻¹ = b*a⁻¹*b⁻¹ := by group
    change ((b*x*b⁻¹)⁻¹).val p q = ∑ i ∈ S, w i * ((b*z i*b⁻¹)⁻¹).val p q
    simp_rw [e]
    exact matrix_mix b (x⁻¹).val (fun i => ((z i)⁻¹).val) S w (fun r s => h (false,r,s)) p q
  · exact matrix_mix b x.val (fun i => (z i).val) S w (fun r s => h (true,r,s)) p q
#print axioms mix_conj
