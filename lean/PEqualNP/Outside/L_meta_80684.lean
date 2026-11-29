import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37544933954 (6 * i.val + j.val)) C :=
  ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 26]⟩], 30⟩, by simp [PEqualNP.MetaComplexity.Monotone2], by decide +kernel, by decide +kernel, by decide +kernel⟩
