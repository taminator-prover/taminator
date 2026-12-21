<p align="center"><img src="assets/taminator.png" alt="Taminator" width="192"></p>

# Taminator

**Tamarin lemmata, proven in Lean by an LLM.**

Repository for the paper
[*LLMs are Zero-Shot Cryptographic Protocol Verifiers*](https://zenodo.org/records/25349043). It contains the code and certificates of the experiments in the paper's first version. This is work in progress, and we'll update the repo as the paper is revised.

Taminator takes a security protocol model written for the [Tamarin prover](https://tamarin-prover.com)
(`.spthy`), translates it into Lean 4 over a deep embedding of Tamarin's formal model, and
lets an LLM agent prove each lemma or its negation. Every proof is checked by the Lean
kernel and collected in a single certificate file. Equational theories outside Tamarin's
reach, such as rings, are supported as written.

```
.spthy ──▶ parser ──▶ Lean statements ──▶ LLM agent ⇄ Lean ──▶ Certificate.lean
```

## Installation

Requirements:
- [uv](https://docs.astral.sh/uv/), which also installs Python;
- Lean 4, via [elan](https://github.com/leanprover/elan). The toolchain is pinned in
  `lean/lean-toolchain`; `install.sh` fetches the prebuilt Mathlib cache (about 5 GB on disk).

```bash
git clone https://github.com/taminator/taminator.git
cd taminator
./install.sh
```

## Usage

```bash
export OPENAI_API_KEY=...
bin/taminator prove --msr examples/Tutorial.spthy   # prove MSR + all lemmata, write the certificate
```

`--model` takes any [PydanticAI](https://ai.pydantic.dev) model, e.g. `anthropic:…` or
`openrouter:…`. `bin/taminator prove --help` lists budgets and time limits.

## Certificates

The certificates from our experiments are in `examples/.taminator/<name>/Certificate.lean`, one for each theory in ` examples/`.

## What is trusted

The Lean kernel, the definitions in `lean/TamarinLib/Core`, and the parser, translator and
certificate check in `taminator/trusted/`. The LLM and the agent code are not.

## Citing

```bibtex
@misc{taminator,
  author = {Fran{\c{c}}ois Hublet and Ahmed Bouhoula and Xenia Hofmeier and Felix Linker and David Basin},
  title  = {{Taminator}: {LLMs} are Zero-Shot Cryptographic Protocol Verifiers},
  year   = {2026},
  url    = {https://zenodo.org/records/25349043},
  note   = {Preprint}
}
```

## License

MIT (see [LICENSE](LICENSE)). Theories in `examples/` taken from other projects remain under their authors' licenses.
