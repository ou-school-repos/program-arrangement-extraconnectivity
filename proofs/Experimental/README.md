# Experimental finite profile proofs

This directory holds the finite profile tables and the A(10,5) cascade that
depends on them. These modules are deliberately excluded from the default
`Proofs` target. Build them explicitly with `cd proofs && lake build Experimental`.

The corresponding claim wrappers remain in `Arrangement.ClaimsResearch`, which
is built with the `Research` target.
