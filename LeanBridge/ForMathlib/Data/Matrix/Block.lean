import TauCeti.Data.Matrix.Block

/-!
# The blocks of a product of block matrices

For matrices `M` and `N` indexed by sums, the blocks of the product `M N` are given by block
multiplication: its upper left block is `M₁₁ N₁₁ + M₁₂ N₂₁`, its lower left block is
`M₂₁ N₁₁ + M₂₂ N₂₁` and its lower right block is `M₂₁ N₁₂ + M₂₂ N₂₂` (Tau Ceti's
`Matrix.toBlocks₁₁_mul`, `Matrix.toBlocks₂₁_mul` and `Matrix.toBlocks₂₂_mul`, with
`Matrix.toBlocks₁₂_mul` for the upper right block). This file declares nothing of its own: it
imports the Tau Ceti module that proves them.
-/
