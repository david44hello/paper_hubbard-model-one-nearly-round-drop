-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.FeeCollar
public import WeakExchange.ExteriorOne
public import WeakExchange.AbsorbGain

@[expose] public section
noncomputable section
namespace OneDrop.Uniform
open WeakExchange HubbardCoexistence HubbardFerro
open scoped Classical

variable {d : Dim} {L q : ℕ} [NeZero L] {ι : Type} [Fintype ι]

def cubeFee (q : ℕ) (c : ℝ) (T : Pair d L → Sites d L → ℝ) (Q : Pair d L) :=
  c * ∑ a ∈ corners d L q, T Q a

def Price (Y : Pair d L → ℝ) (W : Window) (π : Law (Region d L)) (ν : Law ι) (t : ι → Pair d L)
    (R μ ε ξ : ℝ) (fee : ℝ) : Prop :=
  ∃ z : ι → Region d L → Pair d L,
    (∀ i, 0 < ν.weight i → ∀ I, 0 < π.weight I → Pair.preserves R (t i) (z i I) Iᶜ) ∧
    π.mean (fun I => ν.mean (fun i => Y (z i I))) ≤
      π.mean (fun I => ν.mean (fun i => (t i).excess W R μ Iᶜ + ε*(t i).q W R Iᶜ)) +
        fee + ξ

end OneDrop.Uniform
