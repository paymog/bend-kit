import { Container, getContainer } from "@cloudflare/containers";

const IDLE_MS = 10 * 60 * 1000;

export class Site extends Container {
  defaultPort = 8080;
  sleepAfter = "10m";
  enableInternet = false;

  fetch(request) {
    this.ctx.storage.kv.put("lastRequest", Date.now());
    return super.fetch(request);
  }

  // sleepAfter alone never fires: its deadline lives in memory, resets on every object wake, and stalls on a leaked in-flight count.
  async alarm(props) {
    const last = this.ctx.storage.kv.get("lastRequest") ?? 0;
    if (this.container.running && Date.now() - last > IDLE_MS) await this.stop();
    return super.alarm(props);
  }
}

export default {
  fetch(request, env) {
    return getContainer(env.SITE, "site").fetch(request);
  },
};
