build-lean:
    lake build

build-rust:
    cargo build --workspace

build: build-lean build-rust

test:
    cargo test --workspace

test-lean:
    lake env lean --run Main.lean

clippy:
    cargo clippy --workspace -- -D warnings

fmt:
    cargo fmt --all

fmt-check:
    cargo fmt --all -- --check

run:
    cargo run -p tpt-syntaxis-core --bin syntaxis

dashboard:
    cargo run -p tpt-syntaxis-dashboard --bin syntaxis-dashboard

publish-dry-run:
    cargo publish --dry-run -p tpt-syntaxis-forge
    cargo publish --dry-run -p tpt-syntaxis-extract
    cargo publish --dry-run -p tpt-syntaxis-minimize
    cargo publish --dry-run -p tpt-syntaxis-audit
    cargo publish --dry-run -p tpt-syntaxis-bridge
    cargo publish --dry-run -p tpt-syntaxis-core
    cargo publish --dry-run -p tpt-syntaxis-publish

clean:
    cargo clean
    lake clean
