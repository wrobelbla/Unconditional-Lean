module

public import Unconditional.Statement.Article
public import Unconditional.SupportDensity

@[expose] public section

/- Pure comparison lemmas. This module imports no pilot proof. -/
noncomputable section
namespace Compare
open MeasureTheory Set Article Unconditional
open scoped ENNReal Pointwise
variable {d : ℕ}

theorem product_volume : (volume : Measure (X d)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) :=
  volume_pi

theorem borel_sets : (inferInstance : MeasurableSpace (X d)) = borel (X d) :=
  BorelSpace.measurable_eq

def eps (b : Fin d → Bool) : X d := fun i => if b i then -1 else 1

theorem valid (b : Fin d → Bool) : Sign (eps b) := by
  intro i
  simp only [eps]
  split <;> simp

theorem acts (b : Fin d → Bool) :
    (fun (x : X d) i => eps b i * x i) = reflect b := by
  funext x i
  simp [eps, reflect, ite_mul]

theorem all_signs {ε : X d} (h : Sign ε) : ∃ b, ε = eps b := by
  refine ⟨fun i => decide (ε i = -1), ?_⟩
  funext i
  rcases h i with hi|hi <;> simp [eps, hi]

theorem validBody (G : Body d) : CB G.carrier := by
  refine ⟨G.interior_nonempty.mono interior_subset, G.compact, G.convex,
    G.interior_nonempty, ?_, ?_⟩
  · ext x
    rw [Set.mem_neg]
    exact ⟨fun h => G.neg_mem h, fun h => by simpa using G.neg_mem h⟩
  · intro ε h x hx
    obtain ⟨b, rfl⟩ := all_signs h
    exact (congrFun (acts b) x).symm ▸ G.signs b x hx

def toBody {G : Set (X d)} (h : CB G) : Body d where
  carrier := G
  compact := h.2.1
  convex := h.2.2.1
  interior_nonempty := h.2.2.2.1
  signs b x hx := by
    rw [← acts b]
    exact h.2.2.2.2.2 (eps b) (valid b) x hx

theorem minkowski (A B : Set (X d)) (θ : ℝ) :
    (1 - θ) • A + θ • B = {z | ∃ x ∈ A, ∃ y ∈ B, z = (1 - θ) • x + θ • y} := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩

theorem validLaw (L : Law d) : LM L.μ := by
  refine ⟨measure_univ, ?_, ?_⟩
  · intro ε h A hA
    obtain ⟨b, rfl⟩ := all_signs h
    rw [acts]
    exact L.signs b A hA
  · intro A B ha hA hb hB θ hθ
    rw [minkowski]
    exact L.logConcave A B hA ha hB hb θ hθ.1 hθ.2

def toLaw {μ : Measure (X d)} (h : LM μ) : Law d where
  μ := μ
  probability := ⟨h.1⟩
  signs b A hA := by rw [← acts b]; exact h.2.1 (eps b) (valid b) A hA
  logConcave A B hA ha hB hb θ ht ht' := by
    rw [← minkowski]
    exact h.2.2 A B ha hA hb hB θ ⟨ht,ht'⟩

theorem bodies_exact (G : Set (X d)) : CB G ↔ ∃ K : Body d, K.carrier = G :=
  ⟨fun h => ⟨toBody h, rfl⟩, by rintro ⟨K,rfl⟩; exact validBody K⟩

theorem laws_exact (μ : Measure (X d)) : LM μ ↔ ∃ L : Law d, L.μ = μ :=
  ⟨fun h => ⟨toLaw h, rfl⟩, by rintro ⟨L,rfl⟩; exact validLaw L⟩

theorem op_body (G : Body d) : maximalG G.carrier = maximal G.uniform := by
  funext f x
  unfold maximalG maximal
  apply iSup_congr
  intro t
  apply iSup_congr
  intro _
  rw [avg_uniform, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

theorem op_law (μ : Measure (X d)) : maximalμ μ = maximal μ := rfl
end Compare
end
