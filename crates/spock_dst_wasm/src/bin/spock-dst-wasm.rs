fn main() -> anyhow::Result<()> {
    spock_dst_wasm::run_standalone(std::env::args().skip(1).collect())
}
